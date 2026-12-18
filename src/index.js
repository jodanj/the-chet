/**
 * Hub - Cloudflare Worker + Durable Object realtime server.
 *
 * Accounts live in a D1 (SQLite) database bound as DB (see wrangler.jsonc). The tables are
 * created automatically on first use. Guests can join without an account (and can chat), but
 * cannot use a username that belongs to an account.
 *
 * Roles are stored on the account (accounts.role = 'owner', 'admin' or 'vip'). To make yourself
 * an owner, change your row in the database, for example:
 *   npx wrangler d1 execute <database-name> --remote --command \
 *     "UPDATE accounts SET role = 'owner' WHERE username_lc = 'yourname'"
 * Owners can then give other accounts VIP or Mod (admin) from the Owner tab of the admin panel.
 *
 * Retention: channel and room messages are deleted after 7 days, private chats (DMs) after 3 days.
 * If storage ever runs out, the oldest messages are deleted to make room for new ones.
 *
 * Polls are stored like messages (item.poll), so they follow the same retention rules.
 * Profile pictures are stored on the account (D1): a small thumbnail for lists/messages and a
 * bigger picture (about 50 KB) for the profile page.
 *
 * Behind CloudFront: set the PROXY_SECRET secret. When a request carries the same value in the
 * x-chet-proxy header, the visitor's address is read from x-real-ip (set by the CloudFront
 * Function). Otherwise the address Cloudflare sees is used, so it cannot be faked.
 *
 * Rooms: any channel named "space:<code>" is private. Only sockets that
 * have entered that code can read it, post in it, or receive its events.
 */

const BOARDS = ['general', 'gaming', 'memes'];
const AV_BOARDS = ['general', 'chill', 'gaming'];
const COLORS = ['default', 'red', 'orange', 'yellow', 'green', 'blue', 'purple', 'pink'];
const EFFECTS = new Set([
  'spinScreen', 'shakeScreen', 'flipScreen', 'invertColors', 'rainbow',
  'blur', 'matrix', 'emojiSpam', 'confetti', 'rickRoll'
]);

const MAX_BOARD_LOG = 100;
const MAX_LINK_LOG = 200;
const MAX_TEXT = 2000;
const MAX_MEDIA_CHARS = 1000000;   // the page shrinks big pictures to fit this
const MAX_FRAME_CHARS = 1040000;   // WebSocket frames stay just under 1 MiB

const BOARD_MAX_AGE_MS = 7 * 24 * 60 * 60 * 1000;   // channels and rooms: deleted after 7 days
const LINK_MAX_AGE_MS = 3 * 24 * 60 * 60 * 1000;    // private chats (DMs): deleted after 3 days
const PURGE_EVERY_MS = 60 * 60 * 1000;              // ...checked once an hour
const EVICT_BATCH = 200;                            // how many oldest messages to drop when storage is full

const PBKDF2_ITERS = 100000;                  // the most Workers allows
const SESSION_TTL_MS = 30 * 24 * 60 * 60 * 1000;
const ACCOUNT_NAME_RE = /^[A-Za-z0-9_.-]{3,20}$/;
const GUEST_NAME_RE = /^guest\d*$/i;           // reserved for guests
const DUMMY_SALT = '00000000000000000000000000000000';

const BURST_COUNT = 9, BURST_WINDOW_MS = 3000;
const AUTO_PACE_MS = 5 * 60 * 1000, AUTO_PACE_GAP_MS = 3000;

const MAX_HIDDEN = 100;
const BAR_MODES = ['full', 'mute', 'dm'];

const SPACE_RE = /^space:[a-z0-9-]{3,20}$/;
const MAX_SPACES_PER_USER = 10;
const MAX_SPACES_TOTAL = 200;

const MAX_AVATAR_CHARS = 72000;               // ~50 KB picture once base64-encoded
const MAX_THUMB_CHARS = 12000;                // small version used in lists and messages
const AVATAR_RE = /^data:image\/(?:jpeg|png|webp);base64,[A-Za-z0-9+/]+={0,2}$/;
const MAX_AVATAR_REQ = 40;
const OFFLINE_CACHE_MS = 30000;
const MAX_OFFLINE = 500;

const POLL_DURATIONS = new Set([0, 3600e3, 86400e3, 259200e3]);   // none, 1 hour, 1 day, 3 days
const MAX_POLL_Q = 200, MAX_POLL_OPT = 80, MIN_POLL_OPTS = 2, MAX_POLL_OPTS = 10;

const REAL_IP_RE = /^[0-9a-fA-F:.]{3,45}$/;

const UUID_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const EMOJI_RE = /^\P{ASCII}{1,10}$/u;

// ---------- helpers ----------

const send = (ws, data) => {
  try { ws.send(JSON.stringify(data)); } catch { /* socket closed */ }
};
const bg = (promise) => promise.catch((err) => console.error('storage error:', err));
const lc = (s) => String(s).toLowerCase();
const pad = (n) => String(n).padStart(15, '0');
const bKey = (m) => `b:${m.board}:${pad(m.ts)}-${m.id}`;
const tKey = (m) => `t:${m.thread}:${pad(m.ts)}-${m.id}`;

const clamp = (n, lo, hi, fallback) => {
  n = Number(n);
  if (!Number.isFinite(n)) return fallback;
  return Math.min(hi, Math.max(lo, Math.floor(n)));
};

function cleanName(v) {
  return String(v ?? '')
    .replace(/[\u0000-\u001f\u007f<>]/g, '')
    .replace(/\s+/g, ' ')
    .trim()
    .slice(0, 30);
}

function cleanLine(v, max) {
  return String(v ?? '').replace(/[\u0000-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, max);
}

function cleanPoll(p) {
  if (!p || typeof p !== 'object') return null;
  const question = cleanLine(p.question, MAX_POLL_Q);
  const seen = new Set();
  const options = [];
  for (const o of Array.isArray(p.options) ? p.options.slice(0, 30) : []) {
    const text = cleanLine(o, MAX_POLL_OPT);
    if (!text || seen.has(text.toLowerCase())) continue;
    seen.add(text.toLowerCase());
    options.push({ text, votes: [] });
  }
  if (!question || options.length < MIN_POLL_OPTS || options.length > MAX_POLL_OPTS) return null;
  const dur = POLL_DURATIONS.has(p.duration) ? p.duration : 0;
  return { question, options, multi: !!p.multi, closed: false, ends: dur ? Date.now() + dur : null };
}

function cleanReason(v) {
  return typeof v === 'string' ? v.replace(/[\u0000-\u001f\u007f]/g, '').trim().slice(0, 200) : '';
}

const normSpace = (v) => String(v ?? '').toLowerCase().replace(/[^a-z0-9-]/g, '').slice(0, 20);
const isSpaceBoard = (c) => typeof c === 'string' && SPACE_RE.test(c);
const validBoard = (c) => typeof c === 'string' && (BOARDS.includes(c) || SPACE_RE.test(c));

function safeEqual(input, secret) {
  if (typeof input !== 'string' || typeof secret !== 'string' || !secret) return false;
  const enc = new TextEncoder();
  const a = enc.encode(input);
  const b = enc.encode(secret);
  let diff = a.length ^ b.length;
  const n = Math.max(a.length, b.length);
  for (let i = 0; i < n; i++) diff |= (a[i] ?? 0) ^ (b[i] ?? 0);
  return diff === 0;
}

const toHex = (bytes) => [...bytes].map((b) => b.toString(16).padStart(2, '0')).join('');
const fromHex = (hex) => Uint8Array.from(hex.match(/../g).map((h) => parseInt(h, 16)));
const randomHex = (n) => toHex(crypto.getRandomValues(new Uint8Array(n)));
async function sha256Hex(text) {
  return toHex(new Uint8Array(await crypto.subtle.digest('SHA-256', new TextEncoder().encode(text))));
}
async function hashPassword(password, saltHex) {
  const key = await crypto.subtle.importKey('raw', new TextEncoder().encode(password), 'PBKDF2', false, ['deriveBits']);
  const bits = await crypto.subtle.deriveBits(
    { name: 'PBKDF2', hash: 'SHA-256', salt: fromHex(saltHex), iterations: PBKDF2_ITERS }, key, 256);
  return toHex(new Uint8Array(bits));
}
// Always does the same work, even for names that don't exist.
async function verifyPassword(password, account) {
  const h = await hashPassword(password, account ? account.salt : DUMMY_SALT);
  return !!account && safeEqual(h, account.hash);
}

const roleOf = (u) => (u.isOwner ? 'owner' : u.isAdmin ? 'admin' : u.isVIP ? 'vip' : null);
const isStaff = (u) => !!(u && (u.isAdmin || u.isOwner));

// ---------- Durable Object ----------

export class Hub {
  constructor(ctx, env) {
    this.ctx = ctx;
    this.env = env;

    this.boards = Object.fromEntries(BOARDS.map((c) => [c, []]));
    this.links = new Map();           // thread id -> item[]
    this.linkMembers = new Map();     // thread id -> [{ uuid, name }, { uuid, name }]
    this.barredNames = new Set();
    this.barredIPs = new Set();
    this.notices = new Map();
    this.profiles = new Map();
    this.pace = { enabled: false, duration: 5 };
    this.limitedIPs = new Map();
    this.limitedNames = new Map();
    this.hidden = new Map();          // uuid -> Map(uuid -> name)

    this.lastPostAt = new Map();
    this.pausedUntil = new Map();
    this.recentPosts = new Map();
    this.autoPaceUntil = new Map();
    this.lastTs = 0;

    this.opening = new WeakSet();     // sockets in the middle of signing in
    this.authFails = new Map();       // ip -> { n, t }
    this.signups = new Map();         // ip -> [timestamps]
    this.schemaReady = null;
    this.acctList = null;             // cached list of accounts for the Offline section
    this.acctVer = 0;

    // Keep-alive: the page sends "ping" now and then so proxies don't drop a quiet connection.
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair('ping', 'pong'));

    ctx.blockConcurrencyWhile(async () => {
      await this.load();
      await this.purgeOld();
      if (!(await ctx.storage.getAlarm())) await ctx.storage.setAlarm(Date.now() + PURGE_EVERY_MS);
    });
  }

  // ----- persistence -----

  async load() {
    const meta = await this.ctx.storage.get('meta');
    if (meta) {
      this.barredNames = new Set(meta.bannedUsers || []);
      this.barredIPs = new Set(meta.bannedIPs || []);
      this.notices = new Map(Object.entries(meta.userWarnings || {}));
      this.profiles = new Map(Object.entries(meta.userProfiles || {}));
      this.linkMembers = new Map(Object.entries(meta.dmParticipants || {}));
      this.limitedIPs = new Map(Object.entries(meta.restrictedIPs || {}));
      this.limitedNames = new Map(Object.entries(meta.restrictedUsers || {}));
      this.hidden = new Map(Object.entries(meta.blocks || {}).map(([k, o]) => [k, new Map(Object.entries(o))]));
      if (meta.slowMode) this.pace = meta.slowMode;
    }

    for (const m of (await this.ctx.storage.list({ prefix: 'b:' })).values()) {
      const list = this.boardList(m.board, true);
      if (list) list.push(m);
    }
    for (const m of (await this.ctx.storage.list({ prefix: 't:' })).values()) {
      if (!this.links.has(m.thread)) this.links.set(m.thread, []);
      this.links.get(m.thread).push(m);
    }
  }

  saveMeta() {
    bg(this.ctx.storage.put('meta', {
      bannedUsers: [...this.barredNames],
      bannedIPs: [...this.barredIPs],
      userWarnings: Object.fromEntries(this.notices),
      userProfiles: Object.fromEntries(this.profiles),
      dmParticipants: Object.fromEntries(this.linkMembers),
      restrictedIPs: Object.fromEntries(this.limitedIPs),
      restrictedUsers: Object.fromEntries(this.limitedNames),
      blocks: Object.fromEntries([...this.hidden].map(([k, m]) => [k, Object.fromEntries(m)])),
      slowMode: this.pace
    }));
  }

  nextTimestamp() {
    this.lastTs = Math.max(Date.now(), this.lastTs + 1);
    return this.lastTs;
  }

  // ----- cleanup: 7 days for channels/rooms, 3 days for DMs -----

  async purgeOld() {
    const now = Date.now();
    const boardCutoff = now - BOARD_MAX_AGE_MS;
    const linkCutoff = now - LINK_MAX_AGE_MS;

    for (const list of Object.values(this.boards)) while (list.length && list[0].ts < boardCutoff) list.shift();
    for (const list of this.links.values()) while (list.length && list[0].ts < linkCutoff) list.shift();

    const stale = [];
    for (const [prefix, cutoff] of [['b:', boardCutoff], ['t:', linkCutoff]]) {
      for (const [key, m] of await this.ctx.storage.list({ prefix })) {
        if (m && m.ts < cutoff) stale.push(key);
      }
    }
    for (let i = 0; i < stale.length; i += 128) await this.ctx.storage.delete(stale.slice(i, i + 128));
    this.pruneSpaces();
  }

  async alarm() {
    try { await this.purgeOld(); } catch (err) { console.error('purge failed:', err); }
    await this.ctx.storage.setAlarm(Date.now() + PURGE_EVERY_MS);
  }

  // ----- storage writes that make room by deleting the oldest messages -----

  store(key, value) {
    bg(this.putWithEvict(key, value));
  }

  async putWithEvict(key, value) {
    try {
      await this.ctx.storage.put(key, value);
    } catch (err) {
      console.error('write failed, deleting the oldest messages to make room:', err);
      await this.evictOldest(EVICT_BATCH);
      await this.ctx.storage.put(key, value);
    }
  }

  // Deletes the oldest messages across every channel, room and DM.
  async evictOldest(count) {
    const all = [];
    for (const list of Object.values(this.boards)) for (const m of list) all.push({ m, list, key: bKey(m) });
    for (const list of this.links.values()) for (const m of list) all.push({ m, list, key: tKey(m) });
    all.sort((a, b) => a.m.ts - b.m.ts);

    const victims = all.slice(0, count);
    for (const v of victims) {
      const i = v.list.indexOf(v.m);
      if (i !== -1) v.list.splice(i, 1);
    }
    const keys = victims.map((v) => v.key);
    for (let i = 0; i < keys.length; i += 128) await this.ctx.storage.delete(keys.slice(i, i + 128));
  }

  // ----- board / space helpers -----

  boardList(board, create = false) {
    if (!validBoard(board)) return null;
    if (!this.boards[board] && create && isSpaceBoard(board)) this.boards[board] = [];
    return this.boards[board] || null;
  }

  canAccessBoard(user, board) {
    if (BOARDS.includes(board)) return true;
    return isSpaceBoard(board) && (user.spaces || []).includes(board.slice(6));
  }

  spaceMembers(code) {
    return this.joinedSockets().filter(([, u]) => (u.spaces || []).includes(code)).map(([, u]) => u.name);
  }

  spaceCount() {
    return Object.keys(this.boards).filter((k) => k.startsWith('space:')).length;
  }

  pruneSpaces() {
    for (const [k, list] of Object.entries(this.boards)) {
      if (k.startsWith('space:') && !list.length && !this.spaceMembers(k.slice(6)).length) delete this.boards[k];
    }
  }

  broadcastBoard(board, data, exceptWs = null) {
    if (!isSpaceBoard(board)) return this.broadcast(data, exceptWs);
    const code = board.slice(6);
    const payload = JSON.stringify(data);
    for (const [ws, u] of this.joinedSockets()) {
      if (ws === exceptWs || !(u.spaces || []).includes(code)) continue;
      try { ws.send(payload); } catch { /* ignore */ }
    }
  }

  broadcastSpaceMembers(code) {
    this.broadcastBoard('space:' + code, { type: 'spaceMembers', code, members: this.spaceMembers(code) });
  }

  // ----- socket entry points -----

  async fetch(request) {
    if (request.headers.get('Upgrade') !== 'websocket') {
      return new Response('Not found', { status: 426 });
    }

    const ip = request.headers.get('x-chet-ip') || request.headers.get('cf-connecting-ip') || 'unknown';
    const [client, server] = Object.values(new WebSocketPair());

    if (this.barredIPs.has(ip)) {
      server.accept();
      server.send(JSON.stringify({ type: 'barred', message: 'You are banned from this server (IP ban)' }));
      server.close(4003, 'barred');
      return new Response(null, { status: 101, webSocket: client });
    }

    this.ctx.acceptWebSocket(server);
    server.serializeAttachment({ ip });
    return new Response(null, { status: 101, webSocket: client });
  }

  async webSocketMessage(ws, raw) {
    if (typeof raw !== 'string' || raw.length > MAX_FRAME_CHARS) return;
    let data;
    try { data = JSON.parse(raw); } catch { return; }
    if (!data || typeof data !== 'object' || typeof data.type !== 'string') return;
    try {
      await this.dispatch(ws, data);
    } catch (err) {
      console.error('Error handling', data.type, err);
    }
  }

  async webSocketClose(ws, code) {
    const user = ws.deserializeAttachment();
    const closeCode = code >= 1000 && code < 5000 && ![1005, 1006, 1015].includes(code) ? code : 1000;
    try { ws.close(closeCode, 'closing'); } catch { /* already closed */ }

    if (user && user.name) {
      if (user.av) {
        this.broadcast({ type: 'avLeft', name: user.name, board: user.av });
        this.broadcast({ type: 'avMembers', board: user.av, members: this.avMembers(user.av) });
      }
      for (const code of user.spaces || []) this.broadcastSpaceMembers(code);
      this.broadcast({ type: 'roster', members: this.getRoster() });
    }
  }

  async webSocketError(ws, error) {
    console.error('Socket error:', error);
  }

  // ----- socket helpers -----

  openSockets() {
    return this.ctx.getWebSockets().filter((ws) => ws.readyState === 1);
  }

  joinedSockets() {
    const out = [];
    for (const ws of this.openSockets()) {
      const u = ws.deserializeAttachment();
      if (u && u.name) out.push([ws, u]);
    }
    return out;
  }

  broadcast(data, exceptWs = null) {
    const payload = JSON.stringify(data);
    for (const [ws] of this.joinedSockets()) {
      if (ws === exceptWs) continue;
      try { ws.send(payload); } catch { /* ignore */ }
    }
  }

  sendToUuids(uuids, data) {
    const payload = JSON.stringify(data);
    for (const [ws, u] of this.joinedSockets()) {
      if (uuids.includes(u.uuid)) {
        try { ws.send(payload); } catch { /* ignore */ }
      }
    }
  }

  findMember(name) {
    const n = lc(name ?? '');
    for (const [ws, user] of this.joinedSockets()) {
      if (lc(user.name) === n) return { ws, user };
    }
    return null;
  }

  getRoster() {
    return this.joinedSockets()
      .map(([, u]) => ({ name: u.name, isOwner: !!u.isOwner, isAdmin: !!u.isAdmin, isVIP: !!u.isVIP, color: this.profiles.get(lc(u.name))?.color || 'default' }))
      .sort((a, b) => a.name.localeCompare(b.name));
  }

  avMembers(board) {
    return this.joinedSockets().filter(([, u]) => u.av === board).map(([, u]) => u.name);
  }

  isLinkMember(thread, uuid) {
    const parts = typeof thread === 'string' ? this.linkMembers.get(thread) : null;
    return !!parts && parts.some((p) => p.uuid === uuid);
  }

  canModerate(moderator, target) {
    if (target.isOwner) return false;
    if (moderator.isOwner) return true;
    return !!(moderator.isAdmin && !target.isAdmin);
  }

  modTarget(ws, admin, name) {
    const t = this.findMember(name);
    if (!t) {
      send(ws, { type: 'fault', message: 'User not online' });
      return null;
    }
    if (!this.canModerate(admin, t.user)) {
      send(ws, { type: 'fault', message: 'Cannot moderate this user' });
      return null;
    }
    return t;
  }

  // ----- dispatch -----

  dispatch(ws, data) {
    const user = ws.deserializeAttachment() || {};

    if (data.type === 'open') return this.onOpen(ws, data, user);
    if (!user.name) return;

    if (data.type.startsWith('ctl') && !isStaff(user)) return;

    switch (data.type) {
      case 'entry': return this.onEntry(ws, data, user);
      case 'note': return this.onNote(ws, data, user);
      case 'linkReq': return this.onLinkReq(ws, data, user);
      case 'linkRes': return this.onLinkRes(ws, data, user);
      case 'fetchLog': return this.onFetchLog(ws, data, user);
      case 'fetchNoteLog': return this.onFetchNoteLog(ws, data, user);
      case 'mark': return this.onMark(data, user);
      case 'activity': return this.onActivity(ws, data, user);
      case 'setProfile': return this.onSetProfile(data, user);
      case 'drop': return this.onDrop(ws, data, user);
      case 'hide': return this.onHide(ws, data, user);
      case 'unhide': return this.onUnhide(ws, data, user);

      case 'enterSpace': return this.onEnterSpace(ws, data, user);
      case 'exitSpace': return this.onExitSpace(ws, data, user);

      case 'avOn': return this.onAvOn(ws, data, user);
      case 'avIce': return this.onAvIce(ws);
      case 'avOff': return this.avOff(ws, user);
      case 'logout': return this.onLogout(user);
      case 'getProfile': return this.onGetProfile(ws, data, user);
      case 'setBio': return this.onSetBio(ws, data, user);
      case 'changePassword': return this.onChangePassword(ws, data, user);
      case 'deleteAccount': return this.onDeleteAccount(ws, data, user);
      case 'getAvatars': return this.onGetAvatars(ws, data);
      case 'setAvatar': return this.onSetAvatar(ws, data, user);
      case 'clearAvatar': return this.onClearAvatar(ws, user);
      case 'getOffline': return this.onGetOffline(ws);
      case 'pollVote': return this.onPollVote(ws, data, user);
      case 'pollClose': return this.onPollClose(ws, data, user);
      case 'avOffer': return this.relayAv(user, data, 'avOffer', 'offer');
      case 'avAnswer': return this.relayAv(user, data, 'avAnswer', 'answer');
      case 'avCand': return this.relayAv(user, data, 'avCand', 'candidate');

      case 'ctlEject': return this.onCtlEject(ws, data, user);
      case 'ctlPause': return this.onCtlPause(ws, data, user, 'paused');
      case 'ctlSilence': return this.onCtlPause(ws, data, user, 'silenced');
      case 'ctlBar': return this.onCtlBar(ws, data, user);
      case 'ctlUnbar': return this.onCtlUnbar(ws, data);
      case 'ctlUnbarIp': return this.onCtlUnbarIp(ws, data);
      case 'ctlLift': return this.onCtlLift(ws, data);
      case 'ctlNotice': return this.onCtlNotice(ws, data, user);
      case 'ctlDrop': return this.onCtlDrop(ws, data, user);
      case 'ctlList': return this.onCtlList(ws);
      case 'ctlBanAccount': return this.onCtlBanAccount(ws, data, user);
      case 'ctlDeleteAccount': return this.onCtlDeleteAccount(ws, data, user);
      case 'ctlAnnounce': return this.onCtlAnnounce(ws, data);
      case 'ctlPace': return this.onCtlPace(ws, data);
      case 'ctlClear': return this.onCtlClear(ws, data);
      case 'ctlFx': return this.onCtlFx(ws, data, user);
      case 'ctlFxAll': return this.onCtlFxAll(ws);
      case 'ctlCut': return this.onCtlCut(ws, data, user);
      case 'ctlAccounts': return this.onCtlAccounts(ws, user);
      case 'ctlSetRole': return this.onCtlSetRole(ws, data, user);
    }
  }

  // ----- open -----

  reject(ws, type, message, code = 4001) {
    send(ws, { type, message });
    try { ws.close(code, type); } catch { /* ignore */ }
  }

  // ----- accounts (D1) -----

  ensureSchema() {
    if (!this.schemaReady) {
      const db = this.env.DB;
      this.schemaReady = (async () => {
        await db.batch([
          db.prepare('CREATE TABLE IF NOT EXISTS accounts (id TEXT PRIMARY KEY, username TEXT NOT NULL, username_lc TEXT NOT NULL UNIQUE, salt TEXT NOT NULL, hash TEXT NOT NULL, role TEXT, created INTEGER NOT NULL, bio TEXT, banned INTEGER NOT NULL DEFAULT 0, ban_reason TEXT, avatar TEXT, thumb TEXT)'),
          db.prepare('CREATE TABLE IF NOT EXISTS sessions (token_hash TEXT PRIMARY KEY, account_id TEXT NOT NULL, created INTEGER NOT NULL)'),
          db.prepare('CREATE INDEX IF NOT EXISTS idx_sessions_account ON sessions(account_id)')
        ]);
        // Databases created by the previous version are upgraded in place.
        const { results } = await db.prepare('PRAGMA table_info(accounts)').all();
        const have = new Set((results || []).map((c) => c.name));
        for (const [col, def] of [['bio', 'TEXT'], ['banned', 'INTEGER NOT NULL DEFAULT 0'], ['ban_reason', 'TEXT'], ['avatar', 'TEXT'], ['thumb', 'TEXT']]) {
          if (!have.has(col)) await db.prepare(`ALTER TABLE accounts ADD COLUMN ${col} ${def}`).run();
        }
      })().catch((err) => { this.schemaReady = null; throw err; });
    }
    return this.schemaReady;
  }

  accountByName(name) {
    return this.env.DB.prepare('SELECT id, username, role, salt, hash, banned, ban_reason FROM accounts WHERE username_lc = ?').bind(lc(name)).first();
  }

  accountByToken(tokenHash) {
    return this.env.DB.prepare(
      'SELECT a.id, a.username, a.role, a.banned, a.ban_reason FROM sessions s JOIN accounts a ON a.id = s.account_id WHERE s.token_hash = ? AND s.created > ?'
    ).bind(tokenHash, Date.now() - SESSION_TTL_MS).first();
  }

  async accountIdExists(id) {
    return !!(await this.env.DB.prepare('SELECT 1 AS x FROM accounts WHERE id = ?').bind(id).first());
  }

  // Slows down password guessing and account spam from one address.
  authBlocked(ip) {
    const e = this.authFails.get(ip);
    return !!e && e.n >= 8 && Date.now() - e.t < 10 * 60 * 1000;
  }

  authFail(ip) {
    const now = Date.now();
    let e = this.authFails.get(ip);
    if (!e || now - e.t >= 10 * 60 * 1000) e = { n: 0, t: now };
    e.n++;
    this.authFails.set(ip, e);
  }

  signupBlocked(ip) {
    const recent = (this.signups.get(ip) || []).filter((t) => Date.now() - t < 60 * 60 * 1000);
    this.signups.set(ip, recent);
    return recent.length >= 5;
  }

  // ----- open (sign in as guest, log in, sign up, or resume a saved session) -----

  async onOpen(ws, data, att) {
    if (att.name || this.opening.has(ws)) return;
    this.opening.add(ws);
    try {
      await this.doOpen(ws, data, att);
    } catch (err) {
      console.error('open failed:', err);
      this.reject(ws, 'denied', 'Something went wrong. Please try again.');
    } finally {
      this.opening.delete(ws);
    }
  }

  async doOpen(ws, data, att) {
    const ip = att.ip || 'unknown';
    const db = this.env.DB;
    const mode = ['guest', 'login', 'signup', 'resume'].includes(data.mode) ? data.mode : 'guest';
    const password = typeof data.password === 'string' ? data.password : '';
    let name = cleanName(data.name);
    let account = null;   // { id, username, role, ... }
    let tokenHash = null;

    // 1. Who is this?
    if (mode !== 'guest') {
      if (!db) return this.reject(ws, 'denied', 'Accounts are not set up on this server yet');
      if (this.authBlocked(ip)) return this.reject(ws, 'denied', 'Too many attempts. Try again in a few minutes.');
      await this.ensureSchema();

      if (mode === 'resume') {
        const th = typeof data.token === 'string' && data.token ? await sha256Hex(data.token) : '';
        account = th ? await this.accountByToken(th) : null;
        if (!account) return this.reject(ws, 'denied', 'Session expired. Please log in again.');
        tokenHash = th;
      } else if (mode === 'login') {
        const found = name ? await this.accountByName(name) : null;
        if (!(await verifyPassword(password, found))) {
          this.authFail(ip);
          return this.reject(ws, 'denied', 'Wrong username or password');
        }
        account = found;
      } else {
        if (!ACCOUNT_NAME_RE.test(name) || GUEST_NAME_RE.test(name)) {
          return this.reject(ws, 'denied', 'Usernames are 3-20 letters, numbers, _ . or - (and cannot look like "Guest1234")');
        }
        if (password.length < 6 || password.length > 128) {
          return this.reject(ws, 'denied', 'Password must be 6-128 characters');
        }
        if (this.signupBlocked(ip)) return this.reject(ws, 'denied', 'Too many accounts created from this connection. Try again later.');
        if (await this.accountByName(name)) return this.reject(ws, 'denied', 'That username is taken');
      }
      if (account) name = account.username;
      if (account && account.banned) {
        return this.reject(ws, 'denied', 'This account is banned' + (account.ban_reason ? ': ' + account.ban_reason : ''));
      }
    }
    if (!name) return this.reject(ws, 'denied', 'Choose a username');

    // 2. Role: comes only from the account (guests have none).
    let isOwner = false;
    let isAdmin = false;
    let isVIP = false;
    const saved = account ? account.role : null;
    if (saved === 'owner') { isOwner = true; isAdmin = true; }
    else if (saved === 'admin') isAdmin = true;
    else if (saved === 'vip') isVIP = true;

    if (!isAdmin && this.barredNames.has(lc(name))) {
      return this.reject(ws, 'banned', 'You are banned from this server', 4003);
    }

    // 3. Guests may not take a name that belongs to an account.
    let guestUuid = null;
    if (mode === 'guest') {
      if (db) {
        await this.ensureSchema();
        if (await this.accountByName(name)) {
          return this.reject(ws, 'denied', 'That username belongs to an account. Log in, or choose another name.');
        }
      }
      const wanted = typeof data.uuid === 'string' && UUID_RE.test(data.uuid) ? data.uuid : null;
      guestUuid = wanted && !(db && await this.accountIdExists(wanted)) ? wanted : crypto.randomUUID();
    }

    // 4. Create / update the account and issue a session.
    let token = null;
    if (mode === 'signup') {
      const salt = randomHex(16);
      const hash = await hashPassword(password, salt);
      const id = crypto.randomUUID();
      try {
        await db.prepare('INSERT INTO accounts (id, username, username_lc, salt, hash, role, created) VALUES (?, ?, ?, ?, ?, NULL, ?)')
          .bind(id, name, lc(name), salt, hash, Date.now()).run();
      } catch {
        return this.reject(ws, 'denied', 'That username is taken');
      }
      account = { id, username: name, role: null };
      this.dropAcctList();
      this.signups.get(ip).push(Date.now());
    }
    if (mode === 'login' || mode === 'signup') {
      token = randomHex(32);
      tokenHash = await sha256Hex(token);
      await db.prepare('INSERT INTO sessions (token_hash, account_id, created) VALUES (?, ?, ?)').bind(tokenHash, account.id, Date.now()).run();
      await db.prepare('DELETE FROM sessions WHERE created < ?').bind(Date.now() - SESSION_TTL_MS).run();
    }

    // Accounts use their account id as the member id, so DMs follow them across devices.
    const uuid = account ? account.id : guestUuid;

    let finalName = name;
    let staleAv = null;
    let staleSpaces = [];
    const clash = this.findMember(name);
    if (clash) {
      if (clash.user.uuid === uuid || account) {
        // Same person reconnecting, or the account owner taking their name back from a guest.
        staleAv = clash.user.av;
        staleSpaces = clash.user.spaces || [];
        clash.ws.serializeAttachment({ ip: clash.user.ip });
        if (clash.user.uuid !== uuid) send(clash.ws, { type: 'denied', message: 'That username was claimed by its account owner' });
        try { clash.ws.close(clash.user.uuid === uuid ? 4000 : 4001, 'Replaced'); } catch { /* ignore */ }
      } else if (/^guest$/i.test(name)) {
        do {
          finalName = `Guest${1000 + Math.floor(Math.random() * 9000)}`;
        } while (this.findMember(finalName));
      } else {
        return this.reject(ws, 'denied', 'That username is already in use');
      }
    }

    ws.serializeAttachment({
      ip, uuid, name: finalName, isOwner, isAdmin, isVIP, av: null, pending: [], spaces: [],
      acct: !!account, th: tokenHash || undefined
    });

    send(ws, { type: 'ready', uuid, name: finalName, isOwner, isAdmin, isVIP, account: !!account, token: token || undefined });
    send(ws, { type: 'linkList', links: this.linkListFor(uuid) });
    send(ws, { type: 'hiddenList', members: [...(this.hidden.get(uuid)?.values() || [])] });
    for (const b of AV_BOARDS) {
      send(ws, { type: 'avMembers', board: b, members: this.avMembers(b) });
    }
    this.broadcast({ type: 'roster', members: this.getRoster() });
    if (staleAv) {
      this.broadcast({ type: 'avLeft', name: finalName, board: staleAv });
      this.broadcast({ type: 'avMembers', board: staleAv, members: this.avMembers(staleAv) });
    }
    for (const code of staleSpaces) this.broadcastSpaceMembers(code);
  }

  async onLogout(user) {
    if (!user.th || !this.env.DB) return;
    try {
      await this.env.DB.prepare('DELETE FROM sessions WHERE token_hash = ?').bind(user.th).run();
    } catch (err) { console.error('logout failed:', err); }
  }

  linkListFor(uuid) {
    const out = [];
    for (const [thread, parts] of this.linkMembers) {
      if (!parts.some((p) => p.uuid === uuid)) continue;
      const other = parts.find((p) => p.uuid !== uuid);
      if (other) out.push({ thread, with: other.name });
    }
    return out;
  }

  // ----- spaces -----

  onEnterSpace(ws, data, user) {
    const code = normSpace(data.code);
    if (code.length < 3) {
      send(ws, { type: 'fault', message: 'Room codes need 3-20 letters, numbers or dashes' });
      return;
    }
    const restore = !!data.restore;
    const spaces = user.spaces || [];
    if (spaces.includes(code)) {
      send(ws, { type: 'spaceIn', code, restore });
      send(ws, { type: 'spaceMembers', code, members: this.spaceMembers(code) });
      return;
    }
    if (spaces.length >= MAX_SPACES_PER_USER) {
      send(ws, { type: 'fault', message: `You can be in at most ${MAX_SPACES_PER_USER} rooms` });
      return;
    }

    const board = 'space:' + code;
    if (!this.boards[board]) {
      if (this.spaceCount() >= MAX_SPACES_TOTAL) this.pruneSpaces();
      if (this.spaceCount() >= MAX_SPACES_TOTAL) {
        send(ws, { type: 'fault', message: 'Too many rooms right now, try again later' });
        return;
      }
      this.boards[board] = [];
    }

    user.spaces = [...spaces, code];
    ws.serializeAttachment(user);
    send(ws, { type: 'spaceIn', code, restore });
    this.broadcastSpaceMembers(code);
  }

  onExitSpace(ws, data, user) {
    const code = normSpace(data.code);
    if (!(user.spaces || []).includes(code)) return;
    user.spaces = user.spaces.filter((r) => r !== code);
    ws.serializeAttachment(user);
    send(ws, { type: 'spaceOut', code });
    this.broadcastSpaceMembers(code);
  }

  // ----- entries -----

  buildItem(user, data, body, media, poll) {
    const profile = this.profiles.get(lc(user.name));
    return {
      id: crypto.randomUUID(),
      by: user.name,
      body,
      ts: this.nextTimestamp(),
      role: roleOf(user),
      color: profile?.color || 'default',
      ref: typeof data.ref === 'string' ? data.ref.slice(0, 64) : null,
      marks: {},
      media,
      ...(poll ? { poll } : {})
    };
  }

  readContent(ws, data) {
    if (data.poll != null) {
      const poll = cleanPoll(data.poll);
      if (!poll) {
        send(ws, { type: 'fault', message: `A poll needs a question and ${MIN_POLL_OPTS}-${MAX_POLL_OPTS} different options` });
        return null;
      }
      return { body: '', media: null, poll };
    }
    const body = typeof data.body === 'string' ? data.body.slice(0, MAX_TEXT) : '';
    let media = null;
    if (data.media != null) {
      const u = data.media;
      const okData = typeof u === 'string' && u.startsWith('data:image/') && u.length <= MAX_MEDIA_CHARS;
      if (!okData) {
        send(ws, { type: 'fault', message: 'Image is invalid or too large' });
        return null;
      }
      media = u;
    }
    if (!body.trim() && !media) return null;
    return { body, media };
  }

  checkPaused(ws, user) {
    const until = this.pausedUntil.get(lc(user.name));
    if (until && until > Date.now()) {
      send(ws, { type: 'fault', message: `You are muted for another ${Math.ceil((until - Date.now()) / 1000)}s` });
      return false;
    }
    return true;
  }

  limitOf(user) {
    const a = this.limitedIPs.get(user.ip);
    const b = this.limitedNames.get(lc(user.name));
    return a === 'mute' || b === 'mute' ? 'mute' : a || b || null;
  }

  checkLimited(ws, user, isLink) {
    const r = this.limitOf(user);
    if (r === 'mute' || (r === 'dm' && !isLink)) {
      send(ws, { type: 'fault', message: r === 'mute' ? 'You are muted and cannot send messages' : 'You can only send direct messages' });
      return false;
    }
    return true;
  }

  checkBurst(ws, user) {
    if (isStaff(user) || user.isVIP) return true;
    const key = lc(user.name);
    const now = Date.now();
    const recent = (this.recentPosts.get(key) || []).filter((t) => now - t < BURST_WINDOW_MS);
    const until = this.autoPaceUntil.get(key) || 0;
    if (until > now && recent.length && now - recent[recent.length - 1] < AUTO_PACE_GAP_MS) {
      const wait = Math.ceil((AUTO_PACE_GAP_MS - (now - recent[recent.length - 1])) / 1000);
      send(ws, { type: 'fault', message: `Slow mode: wait ${wait}s between messages` });
      return false;
    }
    recent.push(now);
    this.recentPosts.set(key, recent);
    if (recent.length >= BURST_COUNT && until <= now) {
      this.autoPaceUntil.set(key, now + AUTO_PACE_MS);
      send(ws, { type: 'fault', message: 'You were sending messages too fast. Slow mode is on for 5 minutes.' });
    }
    return true;
  }

  onEntry(ws, data, user) {
    if (!validBoard(data.board) || !this.canAccessBoard(user, data.board)) return;
    const content = this.readContent(ws, data);
    if (!content) return;
    if (!this.checkPaused(ws, user)) return;
    if (!this.checkLimited(ws, user, false)) return;

    const key = lc(user.name);
    if (this.pace.enabled && !isStaff(user)) {
      const last = this.lastPostAt.get(key);
      if (last && Date.now() - last < this.pace.duration * 1000) {
        send(ws, { type: 'fault', message: `Slow mode: wait ${this.pace.duration}s between messages` });
        return;
      }
    }
    if (!this.checkBurst(ws, user)) return;
    this.lastPostAt.set(key, Date.now());

    const item = this.buildItem(user, data, content.body, content.media, content.poll);
    item.board = data.board;

    const list = this.boardList(data.board, true);
    if (!list) return;
    list.push(item);
    this.store(bKey(item), item);
    while (list.length > MAX_BOARD_LOG) {
      bg(this.ctx.storage.delete(bKey(list.shift())));
    }

    this.broadcastBoard(data.board, { type: 'entry', item });
  }

  onNote(ws, data, user) {
    if (!this.isLinkMember(data.thread, user.uuid)) return;
    const content = this.readContent(ws, data);
    if (!content) return;
    if (!this.checkPaused(ws, user)) return;
    if (!this.checkLimited(ws, user, true)) return;

    const other = this.linkMembers.get(data.thread).find((p) => p.uuid !== user.uuid);
    if (other) {
      if (this.isHiddenBy(other.uuid, user.uuid)) {
        send(ws, { type: 'fault', message: "You can't send messages to this user" });
        return;
      }
      if (this.isHiddenBy(user.uuid, other.uuid)) {
        send(ws, { type: 'fault', message: 'You blocked this user. Unblock them to send messages.' });
        return;
      }
    }
    if (!this.checkBurst(ws, user)) return;

    const item = this.buildItem(user, data, content.body, content.media, content.poll);
    item.thread = data.thread;

    if (!this.links.has(data.thread)) this.links.set(data.thread, []);
    const list = this.links.get(data.thread);
    list.push(item);
    this.store(tKey(item), item);
    while (list.length > MAX_LINK_LOG) {
      bg(this.ctx.storage.delete(tKey(list.shift())));
    }

    const uuids = this.linkMembers.get(data.thread).map((p) => p.uuid);
    this.sendToUuids(uuids, { type: 'note', item });
  }

  onDrop(ws, data, user) {
    const mine = (m) => m && lc(m.by) === lc(user.name);
    if (data.priv) {
      if (!this.isLinkMember(data.thread, user.uuid)) return;
      const list = this.links.get(data.thread) || [];
      const i = list.findIndex((m) => m.id === data.id);
      if (i === -1 || !mine(list[i])) return;
      const [removed] = list.splice(i, 1);
      bg(this.ctx.storage.delete(tKey(removed)));
      this.sendToUuids(this.linkMembers.get(data.thread).map((p) => p.uuid),
        { type: 'noteDropped', thread: data.thread, id: removed.id });
      return;
    }
    if (!validBoard(data.board) || !this.canAccessBoard(user, data.board)) return;
    const list = this.boardList(data.board) || [];
    const i = list.findIndex((m) => m.id === data.id);
    if (i === -1 || !mine(list[i])) return;
    const [removed] = list.splice(i, 1);
    bg(this.ctx.storage.delete(bKey(removed)));
    this.broadcastBoard(data.board, { type: 'dropped', id: removed.id, board: data.board });
  }

  onFetchLog(ws, data, user) {
    if (!validBoard(data.board) || !this.canAccessBoard(user, data.board)) return;
    send(ws, { type: 'log', board: data.board, items: this.boardList(data.board) || [] });
  }

  onFetchNoteLog(ws, data, user) {
    if (!this.isLinkMember(data.thread, user.uuid)) return;
    send(ws, { type: 'noteLog', thread: data.thread, items: this.links.get(data.thread) || [] });
  }

  onMark(data, user) {
    if (typeof data.emoji !== 'string' || !EMOJI_RE.test(data.emoji)) return;

    let item;
    let recipients = null;
    if (data.priv) {
      if (!this.isLinkMember(data.thread, user.uuid)) return;
      item = (this.links.get(data.thread) || []).find((m) => m.id === data.id);
      recipients = this.linkMembers.get(data.thread).map((p) => p.uuid);
    } else {
      if (!validBoard(data.board) || !this.canAccessBoard(user, data.board)) return;
      item = (this.boardList(data.board) || []).find((m) => m.id === data.id);
    }
    if (!item) return;

    const who = item.marks[data.emoji] || [];
    const i = who.indexOf(user.name);
    if (i === -1) who.push(user.name);
    else who.splice(i, 1);
    if (who.length) item.marks[data.emoji] = who;
    else delete item.marks[data.emoji];

    this.store(data.priv ? tKey(item) : bKey(item), item);

    const update = {
      type: 'markUpdate',
      id: item.id,
      marks: item.marks,
      priv: !!data.priv,
      board: item.board,
      thread: item.thread
    };
    if (recipients) this.sendToUuids(recipients, update);
    else this.broadcastBoard(item.board, update);
  }

  onActivity(ws, data, user) {
    const active = !!data.active;
    if (data.priv) {
      if (!this.isLinkMember(data.thread, user.uuid)) return;
      const others = this.linkMembers.get(data.thread).map((p) => p.uuid).filter((u) => u !== user.uuid);
      this.sendToUuids(others, { type: 'activity', name: user.name, active, priv: true, thread: data.thread });
    } else if (validBoard(data.board) && this.canAccessBoard(user, data.board)) {
      this.broadcastBoard(data.board, { type: 'activity', name: user.name, active, priv: false, board: data.board }, ws);
    }
  }

  onSetProfile(data, user) {
    const color = COLORS.includes(data.color) ? data.color : 'default';
    this.profiles.set(lc(user.name), { color });
    this.saveMeta();
  }

  // ----- polls -----

  // Finds the message a poll action points at, or null when it doesn't exist or isn't allowed.
  findItem(data, user) {
    if (data.priv) {
      if (!this.isLinkMember(data.thread, user.uuid)) return null;
      const item = (this.links.get(data.thread) || []).find((m) => m.id === data.id);
      return item ? { item, priv: true, recipients: this.linkMembers.get(data.thread).map((p) => p.uuid) } : null;
    }
    if (!validBoard(data.board) || !this.canAccessBoard(user, data.board)) return null;
    const item = (this.boardList(data.board) || []).find((m) => m.id === data.id);
    return item ? { item, priv: false, recipients: null } : null;
  }

  publishPoll(found) {
    const { item, priv, recipients } = found;
    this.store(priv ? tKey(item) : bKey(item), item);
    const update = { type: 'pollUpdate', id: item.id, poll: item.poll, priv, board: item.board, thread: item.thread };
    if (recipients) this.sendToUuids(recipients, update);
    else this.broadcastBoard(item.board, update);
  }

  pollOpen(poll) {
    return !poll.closed && !(poll.ends && Date.now() > poll.ends);
  }

  onPollVote(ws, data, user) {
    const found = this.findItem(data, user);
    if (!found || !found.item.poll) return;
    const poll = found.item.poll;
    if (!this.pollOpen(poll)) { send(ws, { type: 'fault', message: 'This poll is closed' }); return; }
    const i = Number.isInteger(data.option) ? data.option : -1;
    if (i < 0 || i >= poll.options.length) return;

    const opt = poll.options[i];
    const had = opt.votes.includes(user.name);
    if (poll.multi) {
      if (had) opt.votes = opt.votes.filter((n) => n !== user.name);
    } else {
      for (const o of poll.options) o.votes = o.votes.filter((n) => n !== user.name);
    }
    if (!had) opt.votes.push(user.name);
    this.publishPoll(found);
  }

  onPollClose(ws, data, user) {
    const found = this.findItem(data, user);
    if (!found || !found.item.poll) return;
    const mine = lc(found.item.by) === lc(user.name);
    if (!mine && !(isStaff(user) && !found.priv)) return;
    if (found.item.poll.closed) return;
    found.item.poll.closed = true;
    this.publishPoll(found);
  }

  // ----- profile pictures -----

  async onGetAvatars(ws, data) {
    const db = this.env.DB;
    if (!db || !Array.isArray(data.names)) return;
    const names = [...new Set(data.names.slice(0, MAX_AVATAR_REQ).map((n) => lc(String(n)).slice(0, 30)).filter(Boolean))];
    if (!names.length) return;
    await this.ensureSchema();
    const { results } = await db.prepare(
      `SELECT username_lc, thumb FROM accounts WHERE username_lc IN (${names.map(() => '?').join(',')})`
    ).bind(...names).all();
    const found = new Map((results || []).map((r) => [r.username_lc, r.thumb]));
    for (const name of names) send(ws, { type: 'avatar', name, pic: found.get(name) || null });
  }

  async onSetAvatar(ws, data, user) {
    if (!user.acct || !this.env.DB) { send(ws, { type: 'fault', message: 'Sign up to set a profile picture' }); return; }
    const { pic, thumb } = data;
    const ok = (v, max) => typeof v === 'string' && v.length <= max && AVATAR_RE.test(v);
    if (!ok(pic, MAX_AVATAR_CHARS) || !ok(thumb, MAX_THUMB_CHARS)) {
      send(ws, { type: 'fault', message: 'That picture is invalid or too large' });
      return;
    }
    await this.ensureSchema();
    await this.env.DB.prepare('UPDATE accounts SET avatar = ?, thumb = ? WHERE id = ?').bind(pic, thumb, user.uuid).run();
    this.broadcast({ type: 'avatarChanged', name: user.name });
    this.ok(ws, 'Profile picture saved');
    await this.onGetProfile(ws, { name: user.name }, user);
  }

  async onClearAvatar(ws, user) {
    if (!user.acct || !this.env.DB) return;
    await this.ensureSchema();
    await this.env.DB.prepare('UPDATE accounts SET avatar = NULL, thumb = NULL WHERE id = ?').bind(user.uuid).run();
    this.broadcast({ type: 'avatarChanged', name: user.name });
    this.ok(ws, 'Profile picture removed');
    await this.onGetProfile(ws, { name: user.name }, user);
  }

  // ----- offline members (accounts that are not connected right now) -----

  dropAcctList() {
    this.acctList = null;
    this.acctVer++;
  }

  async onGetOffline(ws) {
    const db = this.env.DB;
    if (!db) { send(ws, { type: 'offline', members: [] }); return; }
    let rows = this.acctList && Date.now() - this.acctList.t <= OFFLINE_CACHE_MS ? this.acctList.rows : null;
    if (!rows) {
      const ver = this.acctVer;
      await this.ensureSchema();
      const { results } = await db.prepare('SELECT username, role FROM accounts WHERE banned = 0 ORDER BY username_lc LIMIT ?').bind(MAX_OFFLINE).all();
      rows = results || [];
      // Don't keep the result if an account was added, removed or changed while we were reading.
      if (ver === this.acctVer) this.acctList = { t: Date.now(), rows };
    }
    const online = new Set(this.joinedSockets().map(([, u]) => lc(u.name)));
    const members = rows
      .filter((r) => !online.has(lc(r.username)))
      .map((r) => ({
        name: r.username,
        isOwner: r.role === 'owner',
        isAdmin: r.role === 'admin' || r.role === 'owner',
        isVIP: r.role === 'vip',
        color: this.profiles.get(lc(r.username))?.color || 'default'
      }));
    send(ws, { type: 'offline', members });
  }

  // ----- hiding members -----

  isHiddenBy(hiderUuid, otherUuid) {
    return !!this.hidden.get(hiderUuid)?.has(otherUuid);
  }

  sendHiddenList(ws, user) {
    send(ws, { type: 'hiddenList', members: [...(this.hidden.get(user.uuid)?.values() || [])] });
  }

  onHide(ws, data, user) {
    const t = this.findMember(data.target);
    if (!t || t.user.uuid === user.uuid) {
      send(ws, { type: 'fault', message: 'User not online' });
      return;
    }
    const mine = this.hidden.get(user.uuid) || new Map();
    if (mine.size >= MAX_HIDDEN && !mine.has(t.user.uuid)) {
      send(ws, { type: 'fault', message: 'Your block list is full' });
      return;
    }
    mine.set(t.user.uuid, t.user.name);
    this.hidden.set(user.uuid, mine);
    this.saveMeta();
    this.sendHiddenList(ws, user);
  }

  onUnhide(ws, data, user) {
    const mine = this.hidden.get(user.uuid);
    if (!mine) return;
    const name = lc(data.name ?? '');
    for (const [id, n] of mine) if (lc(n) === name) mine.delete(id);
    if (!mine.size) this.hidden.delete(user.uuid);
    this.saveMeta();
    this.sendHiddenList(ws, user);
  }

  // ----- private threads -----

  onLinkReq(ws, data, user) {
    const target = this.findMember(data.target);
    if (!target || target.user.uuid === user.uuid) {
      send(ws, { type: 'fault', message: 'User not online' });
      return;
    }
    if (this.isHiddenBy(target.user.uuid, user.uuid)) {
      send(ws, { type: 'fault', message: "You can't message this user" });
      return;
    }
    if (this.isHiddenBy(user.uuid, target.user.uuid)) {
      send(ws, { type: 'fault', message: 'You blocked this user. Unblock them first.' });
      return;
    }

    const existing = this.findLink(user.uuid, target.user.uuid);
    if (existing) {
      send(ws, { type: 'linkOk', thread: existing, with: target.user.name });
      return;
    }

    const pending = [...(target.user.pending || []).filter((u) => u !== user.uuid), user.uuid].slice(-10);
    target.ws.serializeAttachment({ ...target.user, pending });
    send(target.ws, { type: 'linkReq', from: user.name });
  }

  onLinkRes(ws, data, user) {
    const requester = this.findMember(data.from);
    if (!requester) return;

    const pending = user.pending || [];
    if (!pending.includes(requester.user.uuid)) return;
    ws.serializeAttachment({ ...user, pending: pending.filter((u) => u !== requester.user.uuid) });

    if (!data.accepted) {
      send(requester.ws, { type: 'linkNo', by: user.name });
      return;
    }

    let thread = this.findLink(user.uuid, requester.user.uuid);
    if (!thread) {
      thread = crypto.randomUUID();
      this.linkMembers.set(thread, [
        { uuid: user.uuid, name: user.name },
        { uuid: requester.user.uuid, name: requester.user.name }
      ]);
      this.links.set(thread, []);
      this.saveMeta();
    }
    send(ws, { type: 'linkOk', thread, with: requester.user.name });
    send(requester.ws, { type: 'linkOk', thread, with: user.name });
  }

  findLink(uuidA, uuidB) {
    for (const [thread, parts] of this.linkMembers) {
      if (parts.some((p) => p.uuid === uuidA) && parts.some((p) => p.uuid === uuidB)) return thread;
    }
    return null;
  }

  // ----- audio (signalling only) -----

  onAvOn(ws, data, user) {
    const board = data.board;
    if (!AV_BOARDS.includes(board) || user.av === board) return;
    if (user.av) this.avOff(ws, user);

    const peers = this.avMembers(board);
    user.av = board;
    ws.serializeAttachment(user);

    send(ws, { type: 'avJoined', board, peers });
    this.broadcast({ type: 'avMembers', board, members: this.avMembers(board) });
  }

  // Relay servers for audio. Without a TURN relay, people behind mobile or strict networks cannot hear each other.
  // Optional: set TURN_KEY_ID (var) and TURN_API_TOKEN (secret) from Cloudflare Realtime > TURN.
  async onAvIce(ws) {
    const fallback = [{ urls: ['stun:stun.cloudflare.com:3478', 'stun:stun.l.google.com:19302'] }];
    let iceServers = fallback;
    const id = this.env.TURN_KEY_ID, token = this.env.TURN_API_TOKEN;
    if (id && token) {
      try {
        if (!this.iceCache || this.iceCache.exp < Date.now()) {
          const r = await fetch(`https://rtc.live.cloudflare.com/v1/turn/keys/${id}/credentials/generate-ice-servers`, {
            method: 'POST',
            headers: { Authorization: `Bearer ${token}`, 'Content-Type': 'application/json' },
            body: JSON.stringify({ ttl: 86400 })
          });
          if (r.ok) {
            const j = await r.json();
            if (Array.isArray(j.iceServers) && j.iceServers.length) this.iceCache = { servers: j.iceServers, exp: Date.now() + 6 * 3600 * 1000 };
          }
        }
        if (this.iceCache) iceServers = this.iceCache.servers;
      } catch { /* fall back to STUN only */ }
    }
    send(ws, { type: 'avIce', iceServers, relay: iceServers !== fallback });
  }

  avOff(ws, user) {
    const board = user.av;
    if (!board) return;
    user.av = null;
    ws.serializeAttachment(user);
    this.broadcast({ type: 'avLeft', name: user.name, board });
    this.broadcast({ type: 'avMembers', board, members: this.avMembers(board) });
  }

  relayAv(user, data, type, key) {
    if (!user.av || data[key] == null) return;
    if (JSON.stringify(data[key]).length > 20000) return;
    const target = this.findMember(data.to);
    if (!target || target.user.av !== user.av) return;
    send(target.ws, { type, from: user.name, board: user.av, [key]: data[key] });
  }

  // ----- control actions -----

  ok(ws, message) {
    send(ws, { type: 'ctlOk', message });
  }

  onCtlEject(ws, data, admin) {
    const t = this.modTarget(ws, admin, data.target);
    if (!t) return;
    const reason = cleanReason(data.reason);
    send(t.ws, {
      type: 'ejected',
      message: `You have been kicked${reason ? ': ' + reason : ''}`,
      redirectUrl: 'https://google.com'
    });
    try { t.ws.close(4002, 'ejected'); } catch { /* ignore */ }
    this.ok(ws, `Kicked ${t.user.name}`);
  }

  onCtlPause(ws, data, admin, eventType) {
    const t = this.modTarget(ws, admin, data.target);
    if (!t) return;
    const duration = clamp(data.duration, 1, 86400, 60);
    const reason = cleanReason(data.reason);
    this.pausedUntil.set(lc(t.user.name), Date.now() + duration * 1000);
    const verb = eventType === 'paused' ? 'timed out' : 'muted';
    send(t.ws, {
      type: eventType,
      duration,
      message: `You have been ${verb} for ${duration}s${reason ? ': ' + reason : ''}`
    });
    this.ok(ws, `${verb[0].toUpperCase()}${verb.slice(1)} ${t.user.name} for ${duration}s`);
  }

  onCtlBar(ws, data, admin) {
    const name = cleanName(data.target);
    if (!name) return;
    if (data.banType === 'account') {
      return this.onCtlBanAccount(ws, { target: name, banned: true, reason: data.reason }, admin);
    }
    const banType = ['username', 'ip', 'both'].includes(data.banType) ? data.banType : 'ip';
    const mode = BAR_MODES.includes(data.mode) ? data.mode : 'full';
    const barName = banType !== 'ip';
    const barIp = banType !== 'username';

    const t = this.findMember(name);
    if (t && !this.canModerate(admin, t.user)) {
      send(ws, { type: 'fault', message: 'Cannot moderate this user' });
      return;
    }
    if (!t && !barName) {
      send(ws, { type: 'fault', message: 'User is not online (an IP ban needs an online user)' });
      return;
    }

    const reason = cleanReason(data.reason);
    const ip = t && t.user.ip && t.user.ip !== 'unknown' ? t.user.ip : null;

    if (mode === 'full') {
      if (barName) this.barredNames.add(lc(name));
      if (barIp && ip) this.barredIPs.add(ip);
      this.saveMeta();
      if (t) {
        send(t.ws, { type: 'barred', message: `You have been banned${reason ? ': ' + reason : ''}` });
        try { t.ws.close(4003, 'barred'); } catch { /* ignore */ }
      }
      this.ok(ws, `Banned ${name}`);
      return;
    }

    if (barName) this.limitedNames.set(lc(name), mode);
    if (barIp && ip) this.limitedIPs.set(ip, mode);
    this.saveMeta();
    if (t) {
      send(t.ws, {
        type: 'limited',
        message: (mode === 'mute'
          ? 'You have been muted and can no longer send messages'
          : 'You can no longer chat in channels or rooms, but you can still send DMs') + (reason ? ': ' + reason : '')
      });
    }
    this.ok(ws, `${mode === 'mute' ? 'Muted' : 'Chat-blocked'} ${name} (until removed in the Bans tab)`);
  }

  onCtlUnbar(ws, data) {
    this.barredNames.delete(lc(data.name ?? ''));
    this.saveMeta();
    this.ok(ws, `Unbanned ${data.name}`);
    this.onCtlList(ws);
  }

  onCtlUnbarIp(ws, data) {
    this.barredIPs.delete(data.ip);
    this.saveMeta();
    this.ok(ws, `Unbanned IP ${data.ip}`);
    this.onCtlList(ws);
  }

  onCtlLift(ws, data) {
    if (data.kind === 'ip') this.limitedIPs.delete(data.value);
    else if (data.kind === 'user') this.limitedNames.delete(lc(data.value ?? ''));
    else return;
    this.saveMeta();
    this.ok(ws, `Removed restriction on ${data.value}`);
    this.onCtlList(ws);
  }

  onCtlNotice(ws, data, admin) {
    const t = this.modTarget(ws, admin, data.target);
    if (!t) return;
    const key = lc(t.user.name);
    const count = (this.notices.get(key) || 0) + 1;
    this.notices.set(key, count);
    this.saveMeta();
    send(t.ws, { type: 'notice', message: cleanReason(data.reason) || 'You have been warned', count });
    this.ok(ws, `Warned ${t.user.name} (warning #${count})`);
  }

  onCtlDrop(ws, data, user) {
    if (!validBoard(data.board) || !this.canAccessBoard(user, data.board)) return;
    const list = this.boardList(data.board);
    if (!list) return;
    const i = list.findIndex((m) => m.id === data.id);
    if (i === -1) return;
    const [removed] = list.splice(i, 1);
    bg(this.ctx.storage.delete(bKey(removed)));
    this.broadcastBoard(data.board, { type: 'dropped', id: removed.id, board: data.board });
    this.ok(ws, 'Message deleted');
  }

  async onCtlList(ws) {
    const restricted = [
      ...[...this.limitedNames].map(([value, mode]) => ({ kind: 'user', value, mode })),
      ...[...this.limitedIPs].map(([value, mode]) => ({ kind: 'ip', value, mode }))
    ];
    let accounts;   // only owners see banned accounts
    const me = ws.deserializeAttachment();
    if (me && me.isOwner && this.env.DB) {
      try {
        await this.ensureSchema();
        const { results } = await this.env.DB.prepare('SELECT username FROM accounts WHERE banned = 1 ORDER BY username_lc').all();
        accounts = (results || []).map((r) => r.username);
      } catch (err) { console.error('ban list failed:', err); }
    }
    send(ws, { type: 'barList', names: [...this.barredNames], ips: [...this.barredIPs], restricted, accounts });
  }

  onCtlAnnounce(ws, data) {
    const message = typeof data.message === 'string' ? data.message.trim().slice(0, 500) : '';
    if (!message) return;
    this.broadcast({ type: 'announce', message });
    this.ok(ws, 'Broadcast sent');
  }

  onCtlPace(ws, data) {
    this.pace = { enabled: !!data.enabled, duration: clamp(data.duration, 1, 3600, 5) };
    this.saveMeta();
    this.ok(ws, this.pace.enabled ? `Slow mode on (${this.pace.duration}s)` : 'Slow mode off');
  }

  onCtlClear(ws, data) {
    if (!BOARDS.includes(data.board)) return;
    const keys = this.boards[data.board].map(bKey);
    this.boards[data.board] = [];
    if (keys.length) bg(this.ctx.storage.delete(keys));
    this.broadcast({ type: 'cleared', board: data.board });
    this.ok(ws, `Cleared #${data.board}`);
  }

  onCtlFx(ws, data, admin) {
    if (!EFFECTS.has(data.effect)) return;
    const t = this.modTarget(ws, admin, data.target);
    if (!t) return;
    send(t.ws, { type: data.effect });
    this.ok(ws, `Sent ${data.effect} to ${t.user.name}`);
  }

  onCtlFxAll(ws) {
    this.broadcast({ type: 'confetti' });
    this.ok(ws, 'Confetti sent to everyone');
  }

  onCtlCut(ws, data, admin) {
    const t = this.modTarget(ws, admin, data.target);
    if (!t) return;
    send(t.ws, { type: 'forceDisconnect' });
    try { t.ws.close(4004, 'cut'); } catch { /* ignore */ }
    this.ok(ws, `Disconnected ${t.user.name}`);
  }

  // ----- owner: manage accounts -----

  async onCtlAccounts(ws, user) {
    if (!user.isOwner) return;
    if (!this.env.DB) { send(ws, { type: 'fault', message: 'Accounts are not set up on this server yet' }); return; }
    await this.ensureSchema();
    const { results } = await this.env.DB.prepare('SELECT username, role, banned, created FROM accounts ORDER BY username_lc LIMIT 1000').all();
    send(ws, { type: 'acctList', accounts: results || [] });
  }

  async onCtlSetRole(ws, data, user) {
    if (!user.isOwner || !this.env.DB) return;
    const role = ['admin', 'vip', 'none'].includes(data.role) ? data.role : null;
    if (!role) return;
    await this.ensureSchema();
    const acct = await this.accountByName(cleanName(data.target));
    if (!acct) { send(ws, { type: 'fault', message: 'No such account' }); return; }
    if (acct.role === 'owner') { send(ws, { type: 'fault', message: 'Owner accounts cannot be changed here' }); return; }

    await this.env.DB.prepare('UPDATE accounts SET role = ? WHERE id = ?').bind(role === 'none' ? null : role, acct.id).run();
    this.dropAcctList();

    const label = role === 'admin' ? 'a Mod (admin)' : role === 'vip' ? 'a VIP' : 'a regular member';
    const t = this.findMember(acct.username);
    if (t && t.user.acct) {
      const u = { ...t.user, isOwner: false, isAdmin: role === 'admin', isVIP: role === 'vip' };
      t.ws.serializeAttachment(u);
      send(t.ws, { type: 'role', isOwner: false, isAdmin: u.isAdmin, isVIP: u.isVIP, message: `You are now ${label}` });
      this.broadcast({ type: 'roster', members: this.getRoster() });
    }
    this.ok(ws, `${acct.username} is now ${label}`);
    await this.onCtlAccounts(ws, user);
  }

  // Owner: ban or unban a whole account (it can no longer log in, on any device or address).
  async onCtlBanAccount(ws, data, user) {
    if (!user.isOwner) { send(ws, { type: 'fault', message: 'Only owners can ban accounts' }); return; }
    if (!this.env.DB) return;
    await this.ensureSchema();
    const acct = await this.accountByName(cleanName(data.target));
    if (!acct) { send(ws, { type: 'fault', message: 'No account with that username' }); return; }
    if (acct.role === 'owner') { send(ws, { type: 'fault', message: 'Owner accounts cannot be banned' }); return; }

    const banned = data.banned !== false;
    const reason = cleanReason(data.reason);
    await this.env.DB.prepare('UPDATE accounts SET banned = ?, ban_reason = ? WHERE id = ?')
      .bind(banned ? 1 : 0, banned && reason ? reason : null, acct.id).run();
    this.dropAcctList();

    if (banned) {
      await this.env.DB.prepare('DELETE FROM sessions WHERE account_id = ?').bind(acct.id).run();
      const t = this.findMember(acct.username);
      if (t && t.user.acct) {
        send(t.ws, { type: 'banned', message: `Your account has been banned${reason ? ': ' + reason : ''}` });
        try { t.ws.close(4003, 'banned'); } catch { /* ignore */ }
      }
    }
    this.ok(ws, banned ? `Banned account ${acct.username}` : `Unbanned account ${acct.username}`);
    await this.onCtlAccounts(ws, user);
    await this.onCtlList(ws);
  }

  // ----- profiles -----

  async onGetProfile(ws, data, user) {
    const name = cleanName(data.name);
    if (!name) return;
    const online = this.findMember(name);
    let acct = null;
    if (this.env.DB) {
      await this.ensureSchema();
      acct = await this.env.DB.prepare('SELECT username, role, created, bio, banned, avatar FROM accounts WHERE username_lc = ?').bind(lc(name)).first();
    }
    if (!acct && !online) { send(ws, { type: 'profile', name, deleted: true }); return; }
    const username = acct ? acct.username : online.user.name;
    const out = {
      type: 'profile',
      name: username,
      account: !!acct,
      role: acct ? acct.role || null : null,
      created: acct ? acct.created : null,
      bio: acct && acct.bio ? acct.bio : '',
      pic: acct && acct.avatar ? acct.avatar : null,
      color: this.profiles.get(lc(username))?.color || 'default',
      online: !!online,
      self: lc(username) === lc(user.name)
    };
    if (user.isOwner && acct) out.banned = !!acct.banned;
    send(ws, out);
  }

  async onSetBio(ws, data, user) {
    if (!user.acct || !this.env.DB) return;
    const bio = typeof data.bio === 'string'
      ? data.bio.replace(/[\u0000-\u001f\u007f<>]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, 200) : '';
    await this.ensureSchema();
    await this.env.DB.prepare('UPDATE accounts SET bio = ? WHERE id = ?').bind(bio || null, user.uuid).run();
    this.ok(ws, 'Profile saved');
    await this.onGetProfile(ws, { name: user.name }, user);
  }

  // Checks the signed-in account's password (with the same guessing limits as logging in).
  async confirmPassword(ws, user, password) {
    if (!user.acct || !this.env.DB) return null;
    if (this.authBlocked(user.ip)) { send(ws, { type: 'fault', message: 'Too many attempts. Try again in a few minutes.' }); return null; }
    await this.ensureSchema();
    const acct = await this.accountByName(user.name);
    if (!acct || !(await verifyPassword(typeof password === 'string' ? password : '', acct))) {
      this.authFail(user.ip);
      send(ws, { type: 'fault', message: 'Wrong password' });
      return null;
    }
    return acct;
  }

  async onChangePassword(ws, data, user) {
    const newPw = typeof data.newPassword === 'string' ? data.newPassword : '';
    if (newPw.length < 6 || newPw.length > 128) { send(ws, { type: 'fault', message: 'New password must be 6-128 characters' }); return; }
    const acct = await this.confirmPassword(ws, user, data.password);
    if (!acct) return;
    const salt = randomHex(16);
    const hash = await hashPassword(newPw, salt);
    const db = this.env.DB;
    await db.prepare('UPDATE accounts SET salt = ?, hash = ? WHERE id = ?').bind(salt, hash, acct.id).run();
    // Log out every other device.
    await db.prepare('DELETE FROM sessions WHERE account_id = ? AND token_hash != ?').bind(acct.id, user.th || '').run();
    this.ok(ws, 'Password changed. Other devices were logged out.');
  }

  // Removes an account, its sessions and its DMs, and disconnects it if it is online.
  async deleteAccountData(acct, message) {
    const db = this.env.DB;
    await db.batch([
      db.prepare('DELETE FROM sessions WHERE account_id = ?').bind(acct.id),
      db.prepare('DELETE FROM accounts WHERE id = ?').bind(acct.id)
    ]);

    const keys = [];
    for (const [thread, parts] of [...this.linkMembers]) {
      if (!parts.some((p) => p.uuid === acct.id)) continue;
      for (const m of this.links.get(thread) || []) keys.push(tKey(m));
      this.links.delete(thread);
      this.linkMembers.delete(thread);
      this.sendToUuids(parts.filter((p) => p.uuid !== acct.id).map((p) => p.uuid), { type: 'linkGone', thread });
    }
    for (let i = 0; i < keys.length; i += 128) await this.ctx.storage.delete(keys.slice(i, i + 128));

    this.dropAcctList();
    this.broadcast({ type: 'avatarChanged', name: acct.username });
    this.hidden.delete(acct.id);
    for (const m of this.hidden.values()) m.delete(acct.id);
    this.profiles.delete(lc(acct.username));
    this.notices.delete(lc(acct.username));
    this.saveMeta();

    for (const [ws, u] of this.joinedSockets()) {
      if (u.uuid !== acct.id) continue;
      send(ws, { type: 'accountDeleted', message });
      ws.serializeAttachment({ ip: u.ip });
      try { ws.close(4005, 'account deleted'); } catch { /* ignore */ }
    }
    this.broadcast({ type: 'roster', members: this.getRoster() });
  }

  // You can delete your own account after confirming your password.
  async onDeleteAccount(ws, data, user) {
    const acct = await this.confirmPassword(ws, user, data.password);
    if (!acct) return;
    await this.deleteAccountData(acct, 'Your account was deleted');
  }

  // Owners can delete other accounts (not other owners).
  async onCtlDeleteAccount(ws, data, user) {
    if (!user.isOwner || !this.env.DB) return;
    await this.ensureSchema();
    const acct = await this.accountByName(cleanName(data.target));
    if (!acct) { send(ws, { type: 'fault', message: 'No account with that username' }); return; }
    if (acct.role === 'owner') { send(ws, { type: 'fault', message: 'Owner accounts can only be deleted by their own owner' }); return; }
    await this.deleteAccountData(acct, 'Your account was deleted by an owner');
    this.ok(ws, `Deleted account ${acct.username}`);
    await this.onCtlAccounts(ws, user);
  }
}

// ---------- Worker entry point ----------
// Backend only: the web page is hosted somewhere else (for example S3 + CloudFront) and connects to /s.

// The visitor's address. Behind CloudFront every request comes from CloudFront, so the real address
// is passed in x-real-ip. It is only believed when the secret header matches PROXY_SECRET.
function clientIp(request, env) {
  const direct = request.headers.get('cf-connecting-ip') || 'unknown';
  if (!env.PROXY_SECRET || !safeEqual(request.headers.get('x-chet-proxy') || '', env.PROXY_SECRET)) {
    return { ip: direct, viaProxy: false };
  }
  const real = (request.headers.get('x-real-ip') || '').trim();
  return { ip: REAL_IP_RE.test(real) ? real : direct, viaProxy: true };
}

export default {
  async fetch(request, env) {
    if (request.headers.get('Upgrade') === 'websocket') {
      const headers = new Headers(request.headers);
      headers.set('x-chet-ip', clientIp(request, env).ip);
      headers.delete('x-chet-proxy');
      const hub = env.HUB.get(env.HUB.idFromName('global'));
      return hub.fetch(new Request(request, { headers }));
    }
    const url = new URL(request.url);
    if (url.pathname === '/s') {
      // Setup check: open https://your-site/s?ip - it shows the address the server sees for you.
      if (url.searchParams.has('ip')) return Response.json(clientIp(request, env), { headers: { 'Cache-Control': 'no-store' } });
      return new Response('Not found', { status: 426 });
    }
    return new Response('Chet server is running', {
      headers: { 'X-Content-Type-Options': 'nosniff', 'Strict-Transport-Security': 'max-age=31536000; includeSubDomains' }
    });
  }
};
