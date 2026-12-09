// ==UserScript==
// @name         Argon Survey Guard v13.5 (Access Control + Quiet Mode)
// @namespace    http://tampermonkey.net/
// !!! NEVER CHANGE @name OR @namespace AGAIN. Tampermonkey ties the saved data (Access ID, name, locks) to them.
// !!! A new @name = a NEW script = NEW Access ID + empty storage. Only change @version.
// @version      17.12
// @updateURL    https://raw.githubusercontent.com/rohimgpt/argon-list/main/argon.user.js
// @downloadURL  https://raw.githubusercontent.com/rohimgpt/argon-list/main/argon.user.js
// @description  Argon Survey Guard: repeat-survey detection (topic / question / option matching), admin blocklist, 7/15/30-day locks, sheet log. Changelog: see CHANGELOG.txt
// @match        *://*/*
// @noframes
// @grant        GM_setValue
// @grant        GM_getValue
// @grant        GM_getTab
// @grant        GM_saveTab
// @grant        GM_registerMenuCommand
// @grant        GM_unregisterMenuCommand
// @grant        GM_notification
// @grant        GM_xmlhttpRequest
// @grant        GM_openInTab
// @connect      raw.githubusercontent.com
// @connect      api.github.com
// @connect      argon-track.mdsam7997.workers.dev
// @connect      *
// @run-at       document-start
// ==/UserScript==
// SECURITY NOTE: network is used ONLY to (a) download the admin list (plain JSON data, never executed)
// (b) the manual "Check for update" menu item (reads the @version line of the script file only),
// (c) employee work report to your own server (client ID, employee name, access status, per survey: domain + duration; no full URLs / questions / answers), only if TRACK_URL is set (one report every 6 hours),
// (d) for the admin only: publish changes to that JSON file via the GitHub API, and read the report data from your own server,
// (e) v15.5: read-only GET of logo images (cross-origin) so a pixel fingerprint can be computed. Images are never executed or uploaded.
// No @require, no @resource, no eval.

(function () {
    'use strict';

    /* =====================================================================
     * CONFIG
     * ===================================================================== */
    const MIN = 60 * 1000, HOUR = 60 * MIN, DAY = 24 * HOUR;

    const LOCK_CHOICES = [7, 15, 30];              // admin buttons
    let LOCK_DAYS = 15;                            // changed by the admin list (applyLockDays)
    let LOCK_MS = LOCK_DAYS * DAY;
    const MAX_LOCK_MS = 30 * DAY;                  // locks are KEPT in storage up to 30 days, so switching 7 -> 30 days never loses data
    const LOG_KEEP_MS = 31 * DAY;
    const ACTIVE_TTL_MS = 3 * HOUR;
    const IDLE_MS = 45 * MIN;
    const ADOPT_MS = 5 * MIN;
    const HOST_GAP_MS = 10 * MIN;
    const DONE_MS = 5 * MIN;
    const FAST_MS = 12 * MIN;

    const MIN_QUESTIONS_FOR_FINAL = 3;
    const MIN_MATCHES = 3;                         // v16.1: back to 3 strong matches on 2 pages for maximum accuracy
    const MIN_MATCH_PAGES = 2;
    const SINGLE_PAGE_MATCHES = 6;

    /* v14.8 / v14.9 FIRST PAGE EXEMPTION */
    const SKIP_FIRST_PAGE = true;
    const MAX_P1_FPS = 60;

    /* v15.0 DEEP PAGE SCAN */
    const DEEP_SCAN = true;
    const MAX_DEEP_EXTRA = 14;
    const MAX_DEEP_CANDIDATES = 30;
    const MAX_FINGERPRINTS_DEEP = 34;
    const MAX_CANDIDATES_DEEP = 45;
    const MAX_FALLBACK_DEEP = 24;
    const MAX_OPTION_SETS = 8;
    const OPTION_COMBO_MIN_HITS = 3;
    const MAX_GRID_TABLES = 6;
    const MAX_GRID_ROWS = 60;
    const MAX_GRID_STATEMENTS = 8;
    const MIN_PAGE2_FOR_FRESH = 3;                 // v16.1: back to 3 page-2 questions before NEW/REPEAT is decided
    const P1_FULL_MIN = 6;                         // v16.8: page 1 with this many real questions = full survey page, do NOT skip it

    /* v14.5 FAST REPEAT */
    const FAST_MIN_QLEN = 40;
    const FAST_REQUIRE_LABELS = 2;
    const NOID_MIN_STRONG = 2;
    const NOID_SINGLE_PAGE = 3;
    const NOID_NO_TOPIC_MATCHES = 8;

    const MAX_KEYS = 400;
    const MAX_SIGNAL_TEXT = 3000;
    const MAX_FINGERPRINTS_PER_PAGE = 20;
    const MAX_QUESTION_CANDIDATES = 30;
    const MAX_FALLBACK_CONTROLS = 12;
    const INITIAL_PAGE_GRACE_MS = 5 * 1000;   // v16.10: was 15s, NEW alert now comes ~5s after the page opens
    const IFRAME_MIN_W = 300, IFRAME_MIN_H = 300;

    const SCAN_DEBOUNCE_MS = 700;
    const MIN_SCAN_INTERVAL_MS = 1200;
    const POLL_MS = 2500;

    const DEBUG = false;

    const QUIET_MODE = true;
    const GREEN_BADGE = true;
    const GREEN_BADGE_MS = 10000;

    /* v15.3: alert sound plays this long, then stops automatically */
    const ALERT_MS = 5000;

    const LOCKS_KEY = 'argon_v10_locks';
    const LOG_KEY = 'argon_v10_log';
    const ACTIVE_KEY = 'argon_v10_active';
    const LASTFINAL_KEY = 'argon_v10_lastfinal';
    /* v16.57: a survey is COMPLETED (sheet row + lock) ONLY when Lootwalls says status=completed. (see CHANGELOG.txt) */
    const ENDSEEN_KEY = 'argon_v16_endseen';
    const ENDSEEN_MS = 2 * 60 * 1000;   // v16.89: 2 minutes: Lootwalls completed must come within 2 min of the survey end
    const FRESH_SEEN_MS = 30 * DAY;
    const FRESH_SEEN_KEY = 'argon_v16_fresh_seen';   // v16.27: surveys that already gave a NEW alert (cleared when the survey is completed)
    const MUTEX_KEY = 'argon_v10_mutex';
    const BACKUP_KEY = 'argon_v10_backup_pre11';

    /* ---------- ADMIN BLOCKLIST CONFIG ---------- */
    const GH_OWNER = 'rohimgpt';
    const GH_REPO = 'argon-list';
    const GH_PATH = 'argon-blocklist.json';
    const GH_BRANCH = 'main';
    const REMOTE_LIST_URL = 'https://raw.githubusercontent.com/' + GH_OWNER + '/' + GH_REPO + '/' + GH_BRANCH + '/' + GH_PATH;
    const REMOTE_REFRESH_MS = 30 * 1000;   /* v16.21: was 5 min -> new blocks arrive in ~30s */
    const ADMIN_KEY = 'argon_v11_admin_list';

    /* ---------- LINK & VISUAL KEYWORD SCAN ---------- */
    const LINK_BLOCK_PAGE = true;
    const LINK_PAGE_BLOCK_ON_ROUTERS = false;
    const LINK_SCAN_MAX = 3000;   // v16.61: was 500
    const VISUAL_IMG_SCAN_MAX = 400;
    const VISUAL_TEXT_SCAN_MAX = 20000;   // v16.63: whole page text (was 1500 = top only). Set back to 1500 if a normal site gets blocked by mistake.
    const VISUAL_BG_SCAN_MAX = 200;
    const VISUAL_CACHE_MS = 250;   // v16.63: was 4000 (a clean result was reused for 4s, so a 1-second flash was missed)
    const INSTANT_GAP_MS = 120;     // v16.63: min gap between two instant checks
    const INSTANT_TICK_MS = 150;    // v16.63: background check interval (was 2000)

    /* ---------- LOGO IMAGE FINGERPRINT (v15.5) ---------- */
    const LOGO_W = 17, LOGO_H = 16;      // 16x16 = 256 bits
    const LOGO_MAXDIST = 24;             // max different bits (of 256) to count as the same logo
    const LOGO_IMG_MAX = 30;
    const LOGO_FETCH_MAX = 15;           // max cross-origin downloads per page
    const POP4 = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];

    /* ---------- ACCESS CONTROL ---------- */
    const FAIL_CLOSED_NO_LIST = true;
    const BLOCKED_SCREEN = 'all';

    /* ---------- USAGE REPORT (heartbeat) CONFIG ---------- */
    const TRACK_URL = 'https://argon-track.mdsam7997.workers.dev';
    const TRACK_INGEST_KEY = '0a47986d4c6ea4d469fcf6ad430c7d8befdf2f64d5a4ffe6';
    const HEARTBEAT_MS = 6 * HOUR;
    const TRACK_MAX_ROWS = 100;
    const SYNC_KEY = 'argon_v13_sync';
    const HB_KEY = 'argon_v13_hb';
    const NAME_SENT_KEY = 'argon_v13_name_sent';
    const NAME_ASKED_KEY = 'argon_v13_name_asked';
    const NAME_KEY = 'argon_v13_emp_name';
    const NOTIFY_KEY = 'argon_v13_state_notify';
    const TRACK_TOKEN_KEY = 'argon_v13_track_admin_token';
    const SCRIPT_URL = 'https://raw.githubusercontent.com/' + GH_OWNER + '/' + GH_REPO + '/' + GH_BRANCH + '/argon.user.js';

    /* v15.6: built-in keywords (work for every user right after the script update, no GitHub edit needed). (see CHANGELOG.txt) */
    const BUILTIN_BLOCK = {
        domains: [],
        keywords: [
            'lucid', 'attest', 'gfk',
            'strat7', 'strat.7', 'strat-7',
            'harrisx', 'harrisinsights', 'harris-insights', 'harris insights',
            'opinion-v2', 'opinionv2', 'opinion v2',
            'bigvillage', 'big-village', 'big village',
            'potentia'
        ]
    };

    const ADMIN_PASS_HASH = '50900789042efcd0e95f3411bf90793a259af962cf08b0dd5d06b4d60d3c026e';
    const ADMIN_SALT = 'argon-admin|';
    const ADMIN_SESSION_MS = 20 * MIN;
    const TOKEN_KEY = 'argon_v11_gh_token';
    const CLIENT_ID_KEY = 'argon_v12_client_id';
    const ADMIN_FAIL_KEY = 'argon_v11_admin_fail';

    function dbg() { if (DEBUG) console.log.apply(console, ['[Argon]'].concat([].slice.call(arguments))); }

    if (typeof GM_getValue !== 'function' || typeof GM_setValue !== 'function') {
        console.warn('[Argon] GM_getValue/GM_setValue not available. Use Tampermonkey.');
        return;
    }

    const host = location.hostname.toLowerCase();
    const hostIs = (d) => host === d || host.endsWith('.' + d);
    /* v16.62: remember the address the page was LOADED with. (see CHANGELOG.txt) */
    const FIRST_HREF = location.href;
    let NAV_HREF = '';
    try { const n0 = performance.getEntriesByType('navigation')[0]; if (n0 && n0.name) NAV_HREF = n0.name; } catch (e) {}

    const NON_SURVEY_HOSTS = [
        'google.com', 'youtube.com', 'facebook.com', 'deepseek.com', 'openai.com',
        'chatgpt.com', 'claude.ai', 'bing.com', 'yahoo.com', 'reddit.com',
        'wikipedia.org', 'amazon.com', 'netflix.com', 'twitter.com', 'x.com',
        'instagram.com', 'github.com', 'linkedin.com', 'gmail.com', 'outlook.com',
        'localhost', '127.0.0.1'
    ];
    if (NON_SURVEY_HOSTS.some(hostIs)) return;

    const ROUTER_DOMAINS = [
        'samplicio.us', 'dtect.io', 'dynata.com',
        'ssisurveys.com',  'rdsecured.com', 'questmindshare.com',
        'kantar.com', 'navigatorsurveys.com',
        'samplecounts.com', 'sample-cube.com', 'opinionest.com', 'zamplia.com',
        'reachcollective.com', 'opinionelite.com', 'primeopinion.com', 'heycash.com',
        'earnstar.com', 'splitdrop.com', 'swagbucks.com', 'inboxdollars.com',
        'freecash.com', 'fivesurveys.com', 'topsurveys.app', 'surveyjunkie.com',
        'cpx-research.com', 'bitlabs.ai', 'tapresearch.com', 'theoremreach.com',
        'inbrain.ai', 'ayetstudios.com', 'revu.co', 'lootably.com',
        'survey.saysoforgood.com',
        'beasurveytaker.com',
        'surveygpt.com'   // SurveyGPT portal (dashboard / daily survey / offerwall) is a survey wall, never a survey itself: never scanned, never blocked
    ];
    const hostInList = (h, list) => list.some(d => h === d || h.endsWith('.' + d));
    const isRouterDomain = hostInList(host, ROUTER_DOMAINS);
    /* v16.76: ROUTER DOMAINS ARE EXEMPT from every admin block (address, links, text, redirects, referrer, red screen). (see CHANGELOG.txt) */
    const ROUTER_EXEMPT = true;
    function routerExempt() { return ROUTER_EXEMPT && isRouterDomain; }
    const IS_UT = hostIs('usertesting.com');
    /* v16.40: for EVERY survey the topic/keywords are learned from the first 4 REAL (non-profile) pages. (see CHANGELOG.txt) */
    /* v16.41: platforms where EVERY visit has a new link/id and a different topic (Upside = start.dig.one, ShopperMX = inconte (see CHANGELOG.txt) */
    const TOPIC_HOSTS = ['start.dig.one', 'incontext.decipherinc.com', 'nsv.netr.jp', 'participant.use2.usertesting.com', 'bavsurveys.com'];   // Upside, ShopperMX, bavsurveys (v16.69) (only these hosts, not all of decipherinc.com)
    const IS_DIG = TOPIC_HOSTS.some(hostIs);
    /* v17.08: hosts where EVERY survey is the same topic (r9.bavsurveys.com = only the bank / financial services survey). A completed survey on this exact host = any new survey on it is a REPEAT until the lock ends. */
    const SAME_TOPIC_HOSTS = ['r9.bavsurveys.com', 'ccfresearch.qualtrics.com'];
    /* v17.10: the admin can add more same-topic domains from the menu (saved in the GitHub list as "sameTopic"). Exact host only ("www." ignored). */
    const noWww = (h) => String(h || '').toLowerCase().replace(/^www\./, '');
    function sameTopicHosts() {
        const r = gGet(ADMIN_KEY, null) || {};
        return SAME_TOPIC_HOSTS.concat(Array.isArray(r.sameTopic) ? r.sameTopic : []).map(noWww);
    }
    const TOPIC_PAGES = 4;
    const DIG_LEARN_PAGES = 6;   // v16.65: topic hosts - only the FIRST 6 pages of a survey feed the repeat check (topic + question keys). Raise / lower this number to taste.

    const NON_SURVEY_SEGMENTS = new Set([
        'login', 'signin', 'signup', 'register', 'account', 'profile', 'settings',
        'rewards', 'payments', 'withdraw', 'cashout', 'leaderboard', 'referrals',
        'support', 'help', 'faq', 'terms', 'privacy', 'activity', 'entry', 'router', 'profiler',
        'dashboard'   // v16.55: portal home pages list many surveys; they must never be scanned or blocked as one survey
    ]);

    const PROJECT_PATTERNS = [
        { re: /\/selfserve\/([^\/]+\/[^\/]+\/p\d{5,})(?:[\/?#]|$)/i, prefix: 'id::decipher::' },
        { re: /\/selfserve\/([^\/]+\/[^\/?#]+)/i, prefix: 'id::decipher::', strip: /_[pv]\d{1,3}$/i },
        { re: /\/(SV_[a-zA-Z0-9]+)/, prefix: 'id::qualtrics::' },
        { re: /\/pub\/(is\d{4,})/i, prefix: 'id::intellisurvey::' },
        { re: /\/zs\/([a-z0-9]{5,})/i, prefix: 'id::zoho::', hostBound: true },
        { re: /\/e\/(\d{5,})(?:[\/?#]|$)/i, prefix: 'id::netresearch::', hostBound: true },
        { re: /\/(p\d{6,})/i, prefix: 'id::confirmit::', hostBound: true },
        { re: /\/s3\/(\d+\/[^\/?#]+)/i, prefix: 'id::alchemer::' },
        { re: /\/study\/([a-z0-9]{6,})/i, prefix: 'id::study::', hostBound: true, needDigit: true },
        { re: /\/survey\/([a-z0-9_-]{6,})/i, prefix: 'id::general::', hostBound: true, needDigit: true }
    ];
    const GENERIC_IDS = new Set(['overview', 'complete', 'completed', 'intro', 'start', 'thankyou', 'finished', 'status', 'results', 'entry', 'router', 'activity', 'profiler']);
    const ID_PARAMS = ['surveyid', 'survey_id', 'projectid', 'project_id', 'studyid', 'study_id', 'project', 'projid', 'vid', 'ssid', 'surveycode', 'survey_code', 'projectcode', 'project_code', 'projcode'];

    const DYNAMIC_SEG = /^(?:[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}|[0-9a-f]{24,}|(?=.*\d)[a-z0-9_-]{26,})$/i;

    const CTRL_SEL = 'input:not([type=hidden]):not([type=submit]):not([type=button]):not([type=image]):not([type=reset]):not([type=search]):not([type=password]):not([role="combobox"]):not([role="searchbox"]), select, textarea, [role="radio"], [role="checkbox"], [data-argon-choice]';
    const LABEL_SEL = 'label, [role="radio"], [role="checkbox"], option, .answer-label, .choice-text, .row-legend, [data-argon-choice]';
    /* v16.25: button-only surveys (ktrmr / MRI-Simmons "mrlWeb.srf" etc.) have NO input/radio, so nothing was detected. (see CHANGELOG.txt) */
    const CHOICE_HOSTS = ['ktrmr.com'];
    const CHOICE_URL_RE = /\.srf(?:$|\?)|mrlweb|survey|questionnaire/i;
    const CHOICE_NAV_RE = /^(?:next|back|previous|prev|continue|submit|menu|close|ok|okay|skip|done|finish|start|begin|login|log in|sign in|cancel|help|exit|save|home|accept|decline|reject|agree|got it|more|settings)$/i;
    const QUESTION_SELECTORS = ['.QuestionText', '.question-text', '.survey-question', '.q-text', '#question-title', '[data-qa="question"]', 'legend'];
    const CONTAINER_SEL = 'fieldset, [role="group"], [role="radiogroup"], [class*="question" i], [data-question], [id*="question" i]';
    const DEEP_QUESTION_SELECTORS = ['h1', 'h2', 'h3', '[role="heading"]', '.question', '.q-title', '.question-title', '.questionText',
        '.survey-question-text', '[class*="question-title" i]', '[class*="questionText" i]', '[class*="question-text" i]', '[class*="prompt" i]', 'caption'];

    /* =====================================================================
     * STORAGE
     * ===================================================================== */
    function gGet(key, def) {
        try {
            const raw = GM_getValue(key, null);
            if (raw === null || raw === undefined) return def;
            return typeof raw === 'string' ? JSON.parse(raw) : raw;
        } catch (e) { return def; }
    }
    function gSet(key, val) {
        try { GM_setValue(key, JSON.stringify(val)); } catch (e) {}
    }

    function withLock(fn) {
        const me = Math.random().toString(36).slice(2) + Date.now().toString(36);
        const LEASE_MS = 15000;
        const WAIT_MS = 400;          // v16.34: was 3000, page freeze komlo
        const CLAIM_SETTLE_MS = 12;
        const end = Date.now() + WAIT_MS;
        while (Date.now() < end) {
            const now = Date.now();
            const m = gGet(MUTEX_KEY, null);
            const stamp = Number(m && m.ts);
            const stale = !m || !m.o || !Number.isFinite(stamp) || stamp > now + 30000 || now - stamp > LEASE_MS;
            if (stale) {
                gSet(MUTEX_KEY, { o: me, ts: now });
                const settleUntil = Date.now() + CLAIM_SETTLE_MS;
                while (Date.now() < settleUntil) { /* settle */ }
                const claim = gGet(MUTEX_KEY, null);
                if (claim && claim.o === me && Number(claim.ts) === now) {
                    try { return fn(); }
                    finally {
                        const held = gGet(MUTEX_KEY, null);
                        if (held && held.o === me) gSet(MUTEX_KEY, null);
                    }
                }
            }
            const waitUntil = Date.now() + 4;
            while (Date.now() < waitUntil) { /* short wait */ }
        }
        // Timeout: lock holder is probably slow or dead. A tiny race risk is better than losing a lock/log write.
        return fn();
    }

    let tabData = {};
    function tabGet(k) { return tabData[k]; }
    function tabSet(k, v) {
        if (v === undefined) delete tabData[k]; else tabData[k] = v;
        if (typeof GM_saveTab === 'function') {
            try { GM_saveTab(tabData); } catch (e) {}
        }
    }
    function loadTabData(cb) {
        if (typeof GM_getTab === 'function') {
            let done = false;
            const finish = (o) => { if (done) return; done = true; tabData = o || {}; cb(); };
            try { GM_getTab(finish); } catch (e) { finish({}); }
            setTimeout(() => finish({}), 1500);
            return;
        }
        tabData = {};
        cb();
    }
    function initTabId() {
        let id = tabGet('id');
        if (!id) {
            id = Math.random().toString(36).slice(2, 10) + Date.now().toString(36).slice(-4);
            tabSet('id', id);
        }
        return id;
    }
    function noteSeen() {
        const now = Date.now();
        let fs = tabGet('fs');
        if (!fs || fs.host !== host || now - fs.seen > IDLE_MS) {
            tabSet('fs', { host: host, ts: now, seen: now });
        } else if (now - fs.seen > 30000) {
            fs.seen = now;
            tabSet('fs', fs);
        }
    }

    /* v16.77: a NEW attempt must start its own timer. (see CHANGELOG.txt) */
    function resetAttemptTimer() { tabSet('fs', undefined); }

    function normKey(k) {
        return typeof k === 'string' ? k.replace(/^(id::decipher::.+?)_[pv]\d{1,3}$/i, '$1') : k;
    }

    /* ---------- locks ---------- */
    /* v15.8: each lock records the lock duration (days) it was created with,
       so changing LOCK_DAYS later never silently expires or extends old locks. */
    function lockDaysOf(rec) {
        const d = Number(rec && rec.d);
        return (d >= 1 && d <= 30) ? d * DAY : LOCK_MS;
    }
    function lockValid(rec) {
        if (!rec || !Number.isFinite(Number(rec.ts))) return false;
        const age = Date.now() - Number(rec.ts);
        return rec.s === 'completed' && age >= 0 && age < lockDaysOf(rec);
    }
    function loadLocks() {
        const m = gGet(LOCKS_KEY, {});
        const out = {};
        const now = Date.now();
        for (const k of Object.keys(m || {})) {
            let r = m[k];
            if (r && r.s === 'completed' && Number.isFinite(Number(r.ts))) {
                const age = now - Number(r.ts);
                if (age >= 0 && age < MAX_LOCK_MS) {
                    const nk = normKey(k);
                    if (r.pk && normKey(r.pk) !== r.pk) r = { s: r.s, ts: r.ts, pk: normKey(r.pk), h: r.h || '', d: r.d };
                    if (!out[nk] || Number(r.ts) > Number(out[nk].ts)) out[nk] = r;
                }
            }
        }
        return out;
    }
    function mutateLocks(fn) {
        withLock(() => {
            const m = loadLocks();
            fn(m);
            gSet(LOCKS_KEY, m);
        });
    }
    function addLocks(keys, status, ts, pk, h) {
        mutateLocks(m => {
            (keys || []).forEach(k => {
                if (!k) return;
                const ex = m[k];
                if (ex && ex.s === 'completed' && status !== 'completed' && lockValid(ex)) return;
                m[k] = { s: status, ts: ts, pk: pk || '', h: h || '', d: LOCK_DAYS };
            });
        });
    }
    function removeCompletedLocks(keys, ts) {
        mutateLocks(m => {
            (keys || []).forEach(k => { if (m[k] && m[k].s === 'completed' && m[k].ts === ts) delete m[k]; });
        });
    }

    /* ---------- completion log ---------- */
    function loadLog() {
        const a = gGet(LOG_KEY, []);
        const now = Date.now();
        return (Array.isArray(a) ? a : []).filter(r => {
            const ts = Number(r && r.ts);
            const age = now - ts;
            return !!r && Number.isFinite(ts) && age >= 0 && age < LOG_KEEP_MS;
        });
    }
    function mutateLog(fn) {
        withLock(() => {
            const a = loadLog();
            fn(a);
            gSet(LOG_KEY, a);
        });
    }

    /* ---------- active sessions ---------- */
    function loadActive() {
        const a = gGet(ACTIVE_KEY, []);
        const now = Date.now();
        return (Array.isArray(a) ? a : []).filter(e => {
            const ts = Number(e && e.updatedAt);
            const age = now - ts;
            return !!e && Number.isFinite(ts) && age >= 0 && age < ACTIVE_TTL_MS;
        });
    }
    function mutateActive(fn) {
        return withLock(() => {
            const out = fn(loadActive());
            if (out) gSet(ACTIVE_KEY, out);
        });
    }
    function removeEntry(e) {
        if (!e) return;
        mutateActive(l => l.filter(x => x.id !== e.id));
    }
    function referrerHost() {
        try { return document.referrer ? new URL(document.referrer).hostname.toLowerCase() : ''; } catch (e) { return ''; }
    }
    function pickFinalEntry(loose) {
        const l = loadActive();
        const mine = l.find(e => e.tabId === tabId);
        if (mine) return mine;
        const ref = referrerHost();
        const now = Date.now();
        const c = ref ? l.filter(e => now - e.updatedAt < 3 * MIN && e.host === ref) : [];
        if (c.length === 1) return c[0];
        /* v16.25: referrer can be empty after redirects; use the only survey session touched in the last 10 minutes */
        const rec = l.filter(e => now - e.updatedAt < 10 * MIN);
        if (rec.length === 1) return rec[0];
        /* v16.97: NO GUESSING - if several survey sessions are recent and none is clearly this tab's, return nothing (a wrong survey link is worse than no link) */
        void loose;
        return null;
    }

    /* =====================================================================
     * HELPERS
     * ===================================================================== */
    const clean = (s) => (s || '').replace(/\s+/g, ' ').trim();
    const pad2 = (n) => String(n).padStart(2, '0');

    function fmtDT(ts) {
        const d = new Date(ts);
        return d.getFullYear() + '-' + pad2(d.getMonth() + 1) + '-' + pad2(d.getDate()) + ' ' +
            pad2(d.getHours()) + ':' + pad2(d.getMinutes()) + ':' + pad2(d.getSeconds());
    }
    function fmtDate(ts) { return fmtDT(ts).slice(0, 10); }
    function dateKey(ts) { return fmtDate(ts); }
    function fmtDur(ms) {
        if (typeof ms !== 'number') return '';
        const s = Math.floor(ms / 1000);
        return Math.floor(s / 60) + 'm ' + pad2(s % 60) + 's';
    }
    function decodeSafe(s) { try { return decodeURIComponent(s); } catch (e) { return s; } }

    function hashStr(str, seed) {
        seed = seed || 0;
        let h1 = 0xdeadbeef ^ seed, h2 = 0x41c6ce57 ^ seed;
        for (let i = 0, ch; i < str.length; i++) {
            ch = str.charCodeAt(i);
            h1 = Math.imul(h1 ^ ch, 2654435761);
            h2 = Math.imul(h2 ^ ch, 1597334677);
        }
        h1 = Math.imul(h1 ^ (h1 >>> 16), 2246822507) ^ Math.imul(h2 ^ (h2 >>> 13), 3266489909);
        h2 = Math.imul(h2 ^ (h2 >>> 16), 2246822507) ^ Math.imul(h1 ^ (h1 >>> 13), 3266489909);
        return (4294967296 * (2097151 & h2) + (h1 >>> 0)).toString(36);
    }
    function normalizeForHash(s) {
        return s.normalize('NFC').toLowerCase().replace(/[\u0021-\u002F\u003A-\u0040\u005B-\u0060\u007B-\u007E\u00A1-\u00BF\u2000-\u206F\u2190-\u2BFF\uFE00-\uFE0F\uFE30-\uFE4F\uFF01-\uFF20\uFF3B-\uFF40\uFF5B-\uFF65\u2600-\u27BF]/g, ' ').replace(/\s+/g, ' ').trim();
    }
    function pathExcluded() {
        const segs = location.pathname.toLowerCase().split('/').filter(Boolean);
        return segs.some(s => NON_SURVEY_SEGMENTS.has(s));
    }

    function linkKeyFromUrl(s) {
        try {
            const u = new URL(s);
            const h = u.hostname.toLowerCase();
            if (hostInList(h, ROUTER_DOMAINS) || hostInList(h, NON_SURVEY_HOSTS) || h === 'lootwalls.com' || h.endsWith('.lootwalls.com')) return null;
            const segs = u.pathname.split('/').filter(Boolean);
            if (segs.some(x => NON_SURVEY_SEGMENTS.has(x.toLowerCase()))) return null;
            const idx = segs.findIndex(x => /^(?=.*\d)[a-z0-9_-]{8,}$/i.test(x) && !GENERIC_IDS.has(x.toLowerCase()) && !DYNAMIC_SEG.test(x));
            if (idx < 0) return null;
            const keep = segs.slice(0, idx + 1).map(x => DYNAMIC_SEG.test(x) ? '*' : x);
            return 'lk::' + h + '/' + keep.join('/').toLowerCase();
        } catch (e) { return null; }
    }

    function projectKeyFromHref(href) {
        try {
            const url = new URL(href);
            const h = url.hostname.toLowerCase();
            if (hostInList(h, ROUTER_DOMAINS) || hostInList(h, NON_SURVEY_HOSTS) || h === 'lootwalls.com' || h.endsWith('.lootwalls.com')) return null;
            const segs = url.pathname.toLowerCase().split('/').filter(Boolean);
            if (segs.some(s => NON_SURVEY_SEGMENTS.has(s))) return null;
            const path = url.pathname;
            for (const p of PROJECT_PATTERNS) {
                const m = path.match(p.re);
                if (!m) continue;
                let id = m[1].toLowerCase();
                if (p.strip) { const st = id.replace(p.strip, ''); if (st.length >= 2) id = st; }
                if (DYNAMIC_SEG.test(id)) continue;
                if (p.needDigit && !/\d/.test(id)) continue;
                if (GENERIC_IDS.has(id)) continue;
                return p.prefix + (p.hostBound ? h + '::' : '') + id;
            }
            /* v16.27: QuestionPro take-survey links (…questionpro.com/a/TakeSurvey?tt=TOKEN) carry the survey in the tt token; (see CHANGELOG.txt) */
            if (h === 'questionpro.com' || h.endsWith('.questionpro.com')) {
                const tt = url.searchParams.get('tt');
                if (h === 'global-panel.questionpro.com') return null;   /* panel recruitment link: tt is shared by many studies, never a survey ID */
                if (tt && tt.length >= 8 && tt.length < 80) return 'id::questionpro::' + tt.toLowerCase();
            }
            if (h === 'surveymonkey.com' || h.endsWith('.surveymonkey.com')) {
                const sm = path.match(/\/r\/([^\/?#]+)/i);
                if (sm) return 'id::sm::' + sm[1].toLowerCase();
            }
            const kept = [];
            url.searchParams.forEach((val, k) => {
                const kl = k.toLowerCase();
                if (ID_PARAMS.includes(kl) && val.length >= 2 && val.length < 50) kept.push(kl + '=' + val.toLowerCase());
            });
            if (kept.length) return 'id::' + h + '::?' + kept.sort().join('&');
        } catch (e) {}
        return null;
    }
    function extractProjectKey() {
        if (pathExcluded() || isRouterDomain) return null;
        return projectKeyFromHref(location.href);
    }

    function pageBase() {
        let b = host + location.pathname + location.search;
        if (/^#[\/!]/.test(location.hash)) b += location.hash;
        return b;
    }

    /* v16.14: TOPIC KEY — the survey's main topic (page title / h1 / og:title / headings), hashed into a host-independent key (tp::...). (see CHANGELOG.txt) */
    const TOPIC_BOILER_RE = /^(?:thank|welcome|loading|please wait|page \d+|untitled)|^(?:survey|questionnaire|poll|introduction|instructions|consent|screener)$|questions? marked|are required|powered by|privacy|cookie|start survey|begin survey|^(?:you are|are you)(?: a)? human|not a robot|captcha|^(?:please )?verify|^continue\b|accessibility|^(?:click|press) |should take|minutes? to complete|^this survey|takes? (?:about|approximately)|estimated time|\bprogress\b|time remaining|classification purposes?|for classification|following questions (?:are|is) for|statement help|^help$/i;   /* v17.03 */

    /* v16.18: GENERIC topic detection (works for any survey, no per-survey patterns). (see CHANGELOG.txt) */
    const TOPIC_STOP = new Set(('a an the and or but nor for so yet of to in on at by with from into onto over under about above below between within without during before after again once here there when where while which what who whom whose how why that this these those than then them they their theirs its our ours you your yours are was were will would could should shall can may might must have has had having been being did does doing done not any all each every some other another such only just also even still very too more most less least much many few several both either neither whether because since until through against among per via get gets got make makes made say says said go goes went take takes took see seen look looks looked come comes came give gives gave put keep let like likely unlikely want wants need needs think thought feel felt know knew known believe consider considering prefer visit visited use used using uses own owned sell sells selling sold buy buys bought buying purchase purchased purchasing shop shopping shopped aware heard hear mention mentioned include includes including included apply applies applied select selects selected choose chosen choice choices pick please thank thanks yes no none okay next previous prior last first second third following listed list question questions answer answers respond response responses survey surveys screen page pages click continue back button note required optional complete completed completing minute minutes seconds hour hours day days week weeks month months year years time times ago now today recently recent current currently typically usually often ever never always sometimes generally mostly mainly really actually already agree disagree strongly somewhat extremely slightly moderately neutral knowledge best better worse worst good bad great high low higher lower new old one two three four five six seven eight nine ten etc').split(/\s+/));

    /* v16.43: platform / brand-of-the-panel words are never the survey topic */
    ['upside', 'shoppermx', 'shopper', 'decipher', 'incontext', 'dig', 'lootwalls', 'usertesting', 'qualtrics', 'alchemer', 'surveymonkey', 'questionpro']
        .forEach(w => TOPIC_STOP.add(w));

    function topicFreqPhrases(text) {
        const out = {};
        const lines = String(text || '').split(/\n+/).slice(0, 90);
        for (const line of lines) {
            const w = /[?\uFF1F]/.test(line) ? 2 : 1;
            const segs = line.toLowerCase().split(/[?\uFF1F.!;:,()\[\]"\u201C\u201D|\/\u2022\u2013\u2014]+/);
            for (const seg of segs) {
                const toks = seg.match(/[a-z0-9][a-z0-9&'\u2019-]*/g);
                if (!toks) continue;
                let run = [];
                const flush = () => {
                    if (run.length >= 2) {
                        const r = run.slice(0, 8);
                        for (let i = 0; i < r.length; i++)
                            for (let n = 2; n <= 4 && i + n <= r.length; n++) {
                                const ph = r.slice(i, i + n).join(' ');
                                out[ph] = Math.min(5, (out[ph] || 0) + w);
                            }
                    }
                    run = [];
                };
                for (const tk of toks) {
                    const t = tk.replace(/^[-'\u2019&]+|[-'\u2019&]+$/g, '');
                    if (t.length < 3 || !/[a-z]/.test(t) || TOPIC_STOP.has(t)) { flush(); continue; }
                    run.push(t);
                }
                flush();
            }
        }
        return out;
    }

    /* v16.52: PROFILE FILTER FOR TOPIC DETECTION (all surveys, matters most on Upside / ShopperMX). (see CHANGELOG.txt) */
    const PROFILE_OPT_RE = /^(?:male|female|man|woman|non-?binary|transgender|prefer not to (?:say|answer|disclose|specify)|decline to (?:answer|state)|full[- ]?time.*|part[- ]?time.*|self[- ]?employed|retired|student|unemployed.*|homemaker|stay[- ]at[- ]home.*|disabled|married|single|divorced|separated|widowed|never married|domestic partner.*|living with.*|some high school|high school.*|some college.*|associate.*|bachelor.*|master.*|doctora.*|professional degree|vocational.*|trade school|graduate degree|white|caucasian|black|african[- ]american|asian|hispanic|latino|latina|latinx|native american|american indian|alaska native|pacific islander|middle eastern|mixed|multiracial|two or more.*|none of the above|none of these|other(?: \(.*\))?|don'?t know|not sure|yes|no|(?:under|over|less than|more than|at least) \$?[\d,]+.*|\$[\d,]+.*|[\d,]+\s*(?:-|–|to)\s*[\d,]+.*|[\d,]+\+?|[\d,]+ (?:or|and) (?:more|over|older|under|younger|above|below).*|[a-z ]*\d+ years? old)$/i;
    /* v16.54: extra profile / demographic wording used ONLY by topic detection (does not touch fingerprints / repeat logic) */
    const TOPIC_PROF_EXTRA_RE = /\b(?:own or rent|rent or own|homeowner|home ?ownership|type of (?:home|housing|residence)|(?:area|place|neighbou?rhood) (?:you|where you) live|veteran|military|religio\w*|political (?:party|affiliation|views?)|registered (?:to )?vote|sexual orientation|disabilit\w*|health (?:insurance|coverage)|insurance (?:coverage|provider)|student status|currently (?:a )?student|language (?:do you|spoken)|first language|native language|born in|were you born|year (?:were you )?born|about yourself|tell us about you|which of the following apply to you|do you have any pets|pets? (?:in|do)|own a (?:car|vehicle)|how many vehicles|annual (?:household )?(?:income|earnings)|before taxes|pre-?tax|nationality|citizen\w*|zip ?code|postal ?code|(?:select|choose) (?:your|the) (?:age|year|month|day|state|gender))\b/i;
    let topicScan = { prof: 0, other: 0 };
    function topicRawText() {
        let raw = '';
        try { raw = (document.body.innerText || '').slice(0, 6000); } catch (e) { return ''; }
        const skip = new Set();
        topicScan = { prof: 0, other: 0 };
        try {
            const els = document.querySelectorAll(CTRL_SEL);
            const seenC = new Set();
            let n = 0;
            for (const el of els) {
                if (n >= 60) break;
                if (!isActiveControl(el)) continue;
                n++;
                let c = null, q = '';
                try { c = questionContainerFor(el); } catch (e) {}
                try { q = questionNearControl(el); } catch (e) {}
                if (c) { if (seenC.has(c)) continue; seenC.add(c); }
                /* the question text decides when there is one; otherwise the container text */
                const prof = q ? (PROFILE_Q_RE.test(q) || isGenericQuestion(q) || TOPIC_PROF_EXTRA_RE.test(q))
                               : !!(c && (containerGeneric(c) || TOPIC_PROF_EXTRA_RE.test(clean(c.innerText || '').slice(0, 250))));
                if (prof) topicScan.prof++; else topicScan.other++;
                if (!prof || !c) continue;
                String(c.innerText || '').split(/\n+/).forEach(l => { l = clean(l); if (l) skip.add(l); });
            }
        } catch (e) {}
        const out = [];
        let inProf = false;
        for (const line0 of raw.split(/\n+/)) {
            const line = clean(line0);
            if (!line) continue;
            const hasQ = /[?？]/.test(line) || /:\s*$/.test(line);
            if (skip.has(line)) { if (hasQ || line.length > 60) inProf = true; continue; }
            if (PROFILE_Q_RE.test(line) || (hasQ && (isGenericQuestion(line) || TOPIC_PROF_EXTRA_RE.test(line)))) { inProf = true; continue; }
            if (hasQ || line.length > 70) inProf = false;          // a new real question / paragraph ends the profile block
            if (inProf && line.length <= 60) continue;             // short lines under a profile question = its answer options
            const low = line.toLowerCase();
            if (PROFILE_OPT_RE.test(low) || GEO_OPTION_RE.test(low)) continue;
            out.push(line);
        }
        return out.join('\n');
    }
    /* v16.74: TOPIC CATEGORIES (topic hosts only: (see CHANGELOG.txt) */
    const TOPIC_CATEGORIES = true;
    const TOPIC_CAT_MIN_HITS = 3;      // brand / product words of the category needed on one page
    const TOPIC_CAT_DOMINANCE = 1.6;   // best category must have this many times more hits than the second best
    const TOPIC_CATS = {
         "chocolate": "chocolate,hershey,cadbury,snickers,kit kat,kitkat,reese,twix,milky way,three musketeers,butterfinger,baby ruth,almond joy,toblerone,lindt,ghirardelli,godiva,ferrero,rocher,kinder,milka,dairy milk,nestle crunch,rolo,whoppers,m&m,dove chocolate,russell stover,truffle,toffifee,cocoa bar",
         "candy and gum": "candy,candies,gummy,gummies,skittles,starburst,haribo,sour patch,jolly rancher,twizzlers,swedish fish,airheads,laffy taffy,lollipop,tootsie,werther,life savers,mentos,chewing gum,bubble gum,trident,wrigley,juicy fruit,altoids,jelly beans,marshmallow,peeps,mints",
         "biscuits and cookies": "biscuit,cookie,oreo,chips ahoy,digestive,mcvitie,biscoff,nutter butter,fig newton,milano,keebler,famous amos,tim tam,shortbread,wafer,jaffa cake,hobnob,rich tea,graham cracker",
         "salty snacks": "potato chip,crisps,tortilla chip,doritos,cheetos,lays,pringles,fritos,ruffles,tostitos,popcorn,pretzel,smartfood,takis,funyuns,pork rind,cheese puff,snack mix,chex mix,walkers crisps,kurkure,corn chip",
         "snack bars": "granola bar,protein bar,snack bar,cereal bar,nature valley,kind bar,clif bar,quest bar,rxbar,larabar,luna bar,nutri grain,fiber one bar,rice krispies treat,energy bar",
         "cereal": "cereal,cheerios,frosted flakes,froot loops,lucky charms,cap n crunch,rice krispies cereal,corn flakes,raisin bran,special k,granola,oatmeal,quaker oats,honey nut,cinnamon toast crunch,wheaties,kelloggs,general mills,shreddies,weetabix,muesli",
         "ice cream and frozen desserts": "ice cream,gelato,frozen yogurt,popsicle,sorbet,ben & jerry,haagen dazs,magnum,drumstick,klondike,breyers,talenti,frozen dessert,ice pop,cornetto,baskin",
         "yogurt and dairy": "yogurt,yoghurt,greek yogurt,chobani,activia,yoplait,dannon,oikos,kefir,skyr,dairy,whole milk,skim milk,milk carton,sour cream,cream cheese,butter,margarine",
         "cheese": "cheese,cheddar,mozzarella,parmesan,string cheese,shredded cheese,kraft singles,babybel,laughing cow,philadelphia",
         "bread and bakery": "bread,bagel,muffin,croissant,pastry,pastries,donut,doughnut,bakery,wonder bread,sara lee,english muffin,pancake,waffle,pop tart,hostess,twinkie,little debbie,cupcake,brownie,cake",
        "alcohol": "beer,lager,pilsner,ipa,stout,craft beer,heineken,budweiser,bud light,coors,miller lite,corona,modelo,stella artois,guinness,michelob,busch,carlsberg,tiger beer,asahi,sapporo,kirin,pabst,blue moon,sam adams,samuel adams,dos equis,cider,wine,merlot,cabernet,chardonnay,pinot,sauvignon,prosecco,champagne,riesling,malbec,sparkling wine,barefoot,yellow tail,josh cellars,woodbridge,red wine,white wine,rose wine,whiskey,whisky,bourbon,scotch,vodka,rum,gin,tequila,cognac,brandy,liqueur,jack daniel,jim beam,johnnie walker,jameson,absolut,smirnoff,grey goose,bacardi,captain morgan,hennessy,patron,jose cuervo,tanqueray,bombay,baileys,jagermeister,fireball,makers mark,crown royal,hard seltzer,white claw,truly,high noon,vizzy,canned cocktail,ready to drink cocktail,rtd,mikes hard,smirnoff ice,hard lemonade,malt beverage,flavored malt,alcohol,alcoholic drink,alcoholic beverage,liquor,booze,cocktail,happy hour",
         "soft drinks": "soda,soft drink,cola,coca cola,coke,pepsi,sprite,fanta,dr pepper,mountain dew,7up,7 up,root beer,ginger ale,diet coke,mello yello,carbonated drink,fizzy drink",
         "energy and sports drinks": "energy drink,red bull,monster energy,rockstar,celsius,bang energy,prime hydration,gatorade,powerade,body armor,bodyarmor,electrolyte,sports drink,pre workout,liquid iv",
         "juice and smoothies": "juice,orange juice,apple juice,tropicana,minute maid,ocean spray,simply orange,v8,smoothie,naked juice,lemonade,fruit punch,capri sun,kool aid,hawaiian punch,juice box",
         "bottled water": "bottled water,sparkling water,mineral water,flavored water,seltzer,dasani,aquafina,evian,fiji water,smartwater,poland spring,lacroix,la croix,bubly,perrier,san pellegrino,topo chico,spring water",
         "coffee": "coffee,espresso,k cup,keurig,nespresso,folgers,maxwell house,starbucks,dunkin,nescafe,instant coffee,cold brew,ground coffee,latte,creamer",
         "tea": "tea,green tea,black tea,herbal tea,lipton,tazo,twinings,bigelow,celestial seasonings,yogi tea,arizona tea,pure leaf,iced tea,matcha,tea bag,chai",
         "pet food": "pet food,dog food,cat food,kibble,purina,pedigree,iams,blue buffalo,friskies,meow mix,whiskas,royal canin,hills science,dog treat,cat treat,milk bone,greenies",
         "baby care": "diaper,baby wipe,baby formula,infant formula,similac,enfamil,pampers,huggies,baby food,gerber,baby care,pull ups",
         "laundry": "laundry,detergent,tide,persil,ariel,downy,fabric softener,dryer sheet,laundry pod,stain remover,oxiclean,bounce",
         "household cleaning": "dish soap,dishwasher,dishwashing,dawn,cascade,finish tabs,all purpose cleaner,disinfectant,lysol,clorox,windex,bathroom cleaner,toilet cleaner,multi surface,mr clean,swiffer,cleaning spray,bleach",
         "paper and tissue": "paper towel,toilet paper,bath tissue,tissue,napkin,bounty,charmin,kleenex,cottonelle,facial tissue",
         "oral care": "toothpaste,toothbrush,mouthwash,floss,colgate,crest,listerine,sensodyne,oral b,teeth whitening,whitening strips,denture",
         "hair care": "shampoo,conditioner,hair care,hair color,hair dye,hair spray,pantene,head & shoulders,tresemme,garnier,hair gel,dry shampoo",
         "skin care": "skincare,skin care,moisturizer,face wash,cleanser,serum,sunscreen,lotion,body wash,cerave,neutrogena,olay,cetaphil,nivea,aveeno,anti aging,body lotion",
         "deodorant and fragrance": "deodorant,antiperspirant,perfume,cologne,fragrance,body spray,axe,old spice,body mist",
         "shaving": "razor,shaving,shave,gillette,schick,harrys,shaving cream,razor blade,venus",
         "feminine care": "tampon,feminine care,feminine hygiene,sanitary pad,menstrual,always pads,tampax,playtex,panty liner",
         "makeup": "makeup,cosmetics,lipstick,mascara,eyeliner,nail polish,maybelline,covergirl,revlon,lip gloss,concealer,bronzer,eyeshadow",
         "vitamins and health": "vitamin,supplement,probiotic,pain relief,ibuprofen,acetaminophen,tylenol,advil,aleve,cold and flu,allergy,claritin,zyrtec,melatonin,multivitamin,omega 3,protein powder",
         "frozen meals and pizza": "frozen meal,frozen dinner,frozen pizza,digiorno,red baron,stouffer,lean cuisine,hot pockets,frozen food,tv dinner,marie callender,banquet,frozen entree,pizza rolls,totino",
         "canned food and soup": "canned soup,soup,campbell,progresso,canned vegetables,canned beans,canned tuna,canned food,chef boyardee,spam,tomato soup",
         "pasta and noodles": "pasta,spaghetti,macaroni,mac and cheese,barilla,ragu,prego,pasta sauce,tomato sauce,alfredo,noodles,ramen,instant noodles,maruchan,top ramen",
         "condiments and sauces": "ketchup,mustard,mayonnaise,mayo,salad dressing,hot sauce,bbq sauce,barbecue sauce,heinz,hellmann,ranch dressing,soy sauce,sriracha,relish,marinade,salsa",
         "cooking and baking": "cooking oil,olive oil,vegetable oil,baking mix,flour,baking soda,cake mix,betty crocker,pillsbury,cooking spray,spices,seasoning",
         "meat and deli": "deli meat,lunch meat,bacon,sausage,hot dog,ground beef,oscar mayer,hillshire,tyson,jimmy dean,bologna,jerky,beef jerky,jack link,plant based meat,beyond meat,impossible burger",
         "plant based and dairy free": "oat milk,almond milk,soy milk,plant based,oatly,dairy free,vegan,non dairy,alt milk",
         "fast food and restaurants": "fast food,mcdonald,burger king,wendy,taco bell,kfc,subway,domino,pizza hut,chipotle,drive thru,restaurant,food delivery,doordash,uber eats,grubhub",
         "household supplies": "battery,batteries,duracell,energizer,light bulb,air freshener,febreze,glade,candle,trash bag,garbage bag,aluminum foil,plastic wrap,ziploc,storage bag",
         "banking and financial services": "banking,credit union,checking account,savings account,health savings account,hsa,home equity,home equity line of credit,heloc,student loan,personal loan,auto loan,car loan,home loan,mortgage,refinance,credit card,debit card,financial product,financial service,financial institution,investment,brokerage,retirement account,401k,roth ira,wealth management,financial advisor,wells fargo,bank of america,chase bank,citibank,capital one,us bank,pnc,td bank,truist,american express,sofi,fidelity,vanguard,charles schwab,schwab,sallie mae,navient,jpmorgan"   // v17.07: financial services (HSA / HELOC / student loan ...)
        };
    let topicCatRes = null;
    function catNorm(t) { return ' ' + String(t || '').toLowerCase().replace(/[\u2019'`\u00b4]/g, '').replace(/[-\u2013\u2014_]+/g, ' ').replace(/\s+/g, ' ').trim() + ' '; }
    function topicCatRegexes() {
        if (topicCatRes) return topicCatRes;
        topicCatRes = Object.keys(TOPIC_CATS).map(name => {
            const terms = TOPIC_CATS[name].split(',').map(x => catNorm(x).trim()).filter(Boolean)
                .map(x => x.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
            return { name: name, re: new RegExp('(?<![a-z0-9])(?:' + terms.join('|') + ')(?:s|es)?(?![a-z0-9])', 'g') };
        });
        return topicCatRes;
    }
    function topicCategoryOf(text) {
        const t = catNorm(String(text || '').slice(0, 30000));
        const res = [];
        for (const c of topicCatRegexes()) {
            c.re.lastIndex = 0;
            let n = 0;
            while (c.re.exec(t) && n < 40) n++;
            if (n) res.push({ name: c.name, hits: n });
        }
        res.sort((a, b) => b.hits - a.hits);
        const top = res[0], second = res[1];
        if (!top || top.hits < TOPIC_CAT_MIN_HITS) return null;
        if (second && second.hits >= 2 && top.hits < second.hits * TOPIC_CAT_DOMINANCE) return null;   // mixed page: no clear category
        return top;
    }
    let catTpSet = null;
    function isCatTp(k) {
        if (!TOPIC_CATEGORIES) return false;
        if (!catTpSet) { catTpSet = new Set(); Object.keys(TOPIC_CATS).forEach(n => catTpSet.add(topicKeyFromText('category ' + n))); }
        return catTpSet.has(k);
    }
    /* v17.07: category name of a tp:: key (null if it is not a category key) */
    function catNameOfTp(k) {
        if (!TOPIC_CATEGORIES || !String(k).startsWith("tp::")) return null;
        const names = Object.keys(TOPIC_CATS);
        for (let i = 0; i < names.length; i++) if (topicKeyFromText("category " + names[i]) === k) return names[i];
        return null;
    }
    /* returns { normalizedPhrase: { t: displayText, s: score } } for the CURRENT page */
    function topicCandidates() {
        const out = {};
        if (isRouterDomain || hostIs('lootwalls.com') || !document.body) return out;
        const put = (raw, w, minW) => {
            let t = clean(raw).replace(/^[\s\u2022\-\u2013\u2014:;,.]+|[\s\u2022\-\u2013\u2014:;,.]+$/g, '');
            if (t.length > 100) t = t.slice(0, 100).replace(/\s+\S*$/, '');
            const n = normalizeForHash(t).slice(0, 120);
            if (n.length < 8 || n.split(' ').length < (minW || 2)) return;
            if (isGenericQuestion(n) || PROFILE_Q_RE.test(n) || TOPIC_PROF_EXTRA_RE.test(n) || TOPIC_BOILER_RE.test(n) || GEO_OPTION_RE.test(n)) return;
            if (out[n]) out[n].s = Math.min(8, out[n].s + w); else out[n] = { t: t, s: w };
        };
        let raw = '';
        try { raw = topicRawText(); } catch (e) {}   // v16.52: profile questions + their options removed first
        if (topicScan.prof > 0 && topicScan.other === 0) return out;   // v16.54: page has ONLY profile questions -> no topic from it (title / heading / bold included)
        const txt = clean(raw);
        if (IS_DIG && TOPIC_CATEGORIES && txt) {   // v16.74: product category of this page (topic hosts only)
            try { const cat = topicCategoryOf(txt); if (cat) { const cn = 'category ' + cat.name; out[normalizeForHash(cn)] = { t: cn, s: 8 }; } } catch (e) {}
        }
        /* generic frequency phrases */
        try {
            const fq = topicFreqPhrases(raw);
            Object.keys(fq).sort((x, y) => fq[y] - fq[x] || y.length - x.length).slice(0, IS_DIG ? 100 : 60).forEach(ph => put(ph, fq[ph], 2));   // v16.52: topic hosts read more phrases
        } catch (e) {}
        /* v16.43: BRAND / PRODUCT NAMES = runs of Capitalized words in the middle of a line ("Rice Krispies Treats", "Dove Body Wash") */
        try {
            const lines = raw.split(/\n+/).slice(0, 120);
            const CAP = /(?:^|[^A-Za-z0-9])((?:[A-Z][A-Za-z0-9&'\u2019-]{2,})(?:\s+(?:[A-Z][A-Za-z0-9&'\u2019-]{1,}|of|and|&|the)){1,4})/g;
            for (const line of lines) {
                if (line.length > 220) continue;
                let m2;
                CAP.lastIndex = 0;
                while ((m2 = CAP.exec(line))) {
                    const ph = m2[1].replace(/\s+(?:of|and|&|the)$/i, '');
                    const toks = ph.toLowerCase().split(/\s+/);
                    const real = toks.filter(t => t.length >= 3 && !TOPIC_STOP.has(t) && /[a-z]/.test(t));
                    if (real.length >= 2) put(ph, 3, 2);
                }
            }
        } catch (e) {}
        /* extra hints (bonus score only) */
        if (txt) {
            let m;
            if ((m = txt.match(/\b(?:purchase[d]?|bought|buy(?:ing)?|using|used|tried)\s+(?:the\s+|a\s+|an\s+|any\s+)?([A-Za-z0-9&' -]{4,60}?)(?=\s+(?:in|at|from|during|within|over|for|last|recently)\b|[?.,;])/i))) put(m[1], 3, 2);
            if ((m = txt.match(/\bfind\s+(?:the\s+|a\s+|an\s+)?(.{4,80}?)\s+as\s+(?:quickly|fast)\b/i))) put(m[1], 4, 2);
            if ((m = txt.match(/\bin front of\s+(?:the\s+)?(.{4,80}?\b(?:aisle|section|department|shelf|category))\b/i))) put(m[1], 4, 2);
        }
        try {
            const em = document.querySelectorAll('strong, b, em, mark, u');
            for (let i = 0; i < em.length && i < 24; i++) {
                const el = em[i];
                if (!isVisible(el)) continue;
                if (el.closest('label, option, button, td, th, a, [role="radio"], [role="checkbox"]')) continue;
                const t = clean(el.textContent);
                if (raw.indexOf(t) < 0) continue;   // v16.52: bold text that was part of a profile question is ignored
                if (t.length >= 8 && t.length <= 80 && /^[A-Z0-9]/.test(t) && !SCALE_RE.test(t.toLowerCase())) put(t, 2, 2);
            }
        } catch (e) {}
        try {
            const cands = [];
            const og = document.querySelector('meta[property="og:title"], meta[name="twitter:title"]');
            if (og) cands.push(og.getAttribute('content') || '');
            const h1 = document.querySelector('h1');
            if (h1 && isVisible(h1)) cands.push(h1.innerText || '');
            cands.push(document.title || '');
            cands.forEach(c => put(c, 2, 3));
        } catch (e) {}
        return out;
    }
    function topicTextFromPage() {
        const c = topicCandidates();
        const k = Object.keys(c).sort((x, y) => c[y].s - c[x].s || y.length - x.length).slice(0, 3);
        return k.length ? k.map(x => c[x].t).join(' \u2022 ').slice(0, 120) : '';
    }
    /* v16.43: on Upside / ShopperMX the same topic is worded a little differently each time ("treat original rice krispies" vs (see CHANGELOG.txt) */
    function topicCanon(t) {
        const toks = normalizeForHash(clean(t)).split(' ').filter(Boolean)
            .map(w => {
                if (w.length <= 4) return w;
                if (/ies$/.test(w)) return w.replace(/ies$/, 'y');
                if (/ie$/.test(w)) return w.replace(/ie$/, 'y');
                if (/(?:ches|shes|xes|sses)$/.test(w)) return w.replace(/es$/, '');
                if (/s$/.test(w) && !/ss$/.test(w)) return w.replace(/s$/, '');
                return w;
            });
        return Array.from(new Set(toks)).sort().join(' ').slice(0, 120);
    }
    function topicKeyFromText(t) {
        if (IS_DIG) return 'tp::' + hashStr('~' + topicCanon(t), 17);
        return 'tp::' + hashStr(normalizeForHash(clean(t)).slice(0, 120), 13);
    }
    function topicKeyFromPage() { const t = topicTextFromPage(); return t ? topicKeyFromText(t) : ''; }

    /* =====================================================================
     * STATE
     * ===================================================================== */
    let tabId = null;
    let lastHref = location.href;
    let pageEnterTime = Date.now();
    let lastRun = 0;
    let scanTimer = null;
    let lastCheapSig = '';
    let tick = 0;
    let blockActive = false;
    let lastBlock = null;
    let uiHost = null, uiRoot = null, banner = null, bannerTimer = null, overlayEl = null;
    let audioCtx = null;
    let lootHandled = '';
    let menuIds = [];
    let menuCount = -1;
    let menuAdm = null;
    let menuLic = null;
    let started = false;
    let statusLabel = '', statusKind = null, menuStatus = '';
    let gateOpen = false;
    let featuresStarted = false;
    let licHostEl = null;
    let panelHost = null;
    const observedRoots = new WeakSet();

    /* =====================================================================
     * CSV / SPREADSHEET
     * ===================================================================== */
    function csvCell(v) {
        let s = String(v == null ? '' : v);
        if (/^[=+\-@\t\r]/.test(s)) s = "'" + s;
        return '"' + s.replace(/"/g, '""') + '"';
    }
    function repeatKeyOf(r) {
        if (!r) return '';
        if (r.repeatKey) return r.repeatKey;
        const alt = Array.isArray(r.altKeys) ? r.altKeys.filter(Boolean) : [];
        const tp = r.topicKey || alt.find(k => String(k).startsWith('tp::')) || '';
        return r.projectKey || r.linkKey || tp || alt[0] || '';
    }
    /* v16.37: the sheet holds SURVEY links only. */
    function isLootLink(u) {
        try { return /(^|\.)lootwalls\.com$/i.test(new URL(String(u || '')).hostname); } catch (e) { return /lootwalls\.com/i.test(String(u || '')); }
    }
    const UT_PRE_STEP_RE = /[?&]step=(?:screener|legal|consent|nda|terms|welcome|intro|device|setup)(?:[&#]|$)/i;
    function isUtPreStepUrl(u) { u = String(u || ''); return /usertesting\.com/i.test(u) && UT_PRE_STEP_RE.test(u); }
    function stripUtStep(u) {
        u = String(u || '');
        if (!/usertesting\.com/i.test(u)) return u;
        try { const x = new URL(u); x.searchParams.delete('step'); return x.toString(); } catch (e) { return u; }
    }
    /* v16.36: never put secrets (apiKey, userId, tokens) in the exported sheet. Lootwalls links keep only host + path. */
    function safeLink(u) {
        const raw = String(u == null ? '' : u);
        try {
            const x = new URL(raw);
            if (/(^|\.)lootwalls\.com$/i.test(x.hostname)) return x.origin + x.pathname;
            const bad = /^(?:api[-_]?key|key|token|access[-_]?token|auth|password|pass|secret|sig|signature|user[-_]?id|uid|email)$/i;
            Array.from(x.searchParams.keys()).forEach(k => { if (bad.test(k)) x.searchParams.delete(k); });
            return x.toString();
        } catch (e) { return raw.replace(/([?&](?:api[-_]?key|token|user[-_]?id|uid|key|secret)=)[^&#]*/ig, '$1***'); }
    }
    function buildCsv(rows) {
        const head = ['SL', 'Survey Link', 'Start Time', 'End Time', 'Duration', 'Duration (min)', 'Speed Check (12m)', 'Status', 'Verified By', 'Locked Until', 'Domain', 'Repeat Key', 'Topic'];
        const out = [head.map(csvCell).join(',')];
        rows = (rows || []).filter(r => r && (!r.link || (!isLootLink(r.link) && !isUtPreStepUrl(r.link))));   // v16.92: rows with unknown survey link stay in the sheet
        rows.forEach((r, i) => {
            const known = typeof r.durMs === 'number';
            const isDone = (r.status || 'Completed') === 'Completed';
            out.push([
                i + 1,
                r.link ? safeLink(r.link) : '(survey link not found - add by hand)',
                r.start ? fmtDT(r.start) : '',
                fmtDT(r.end || r.ts),
                known ? fmtDur(r.durMs) : '',
                known ? (r.durMs / MIN).toFixed(1) : '',
                !known ? 'UNKNOWN' : (r.durMs < FAST_MS ? 'RED (<12m)' : 'OK (12m+)'),
                r.status || 'Completed',
                r.source || '',
                isDone ? fmtDT(r.ts + (Number(r.ld) >= 1 && Number(r.ld) <= 30 ? r.ld * DAY : LOCK_MS)) : '',
                r.domain || '',
                repeatKeyOf(r),
                r.topic || ''
            ].map(csvCell).join(','));
        });
        return '\uFEFF' + out.join('\r\n');
    }
    function downloadBlob(text, type, filename) {
        const blob = new Blob([text], { type: type });
        const url = URL.createObjectURL(blob);
        const a = document.createElement('a');
        a.href = url;
        a.download = filename;
        (document.body || document.documentElement).appendChild(a);
        a.click();
        a.remove();
        setTimeout(() => URL.revokeObjectURL(url), 10000);
    }
    function downloadRows(rows, filename) {
        downloadBlob(buildCsv(rows), 'text/csv;charset=utf-8;', filename);
    }
    function todaysRows() {
        const k = dateKey(Date.now());
        return loadLog().filter(r => dateKey(r.ts) === k).sort((a, b) => a.ts - b.ts);
    }

    /* =====================================================================
     * BACKUP IMPORT
     * ===================================================================== */
    function importBackupText(text) {
        let d;
        try { d = JSON.parse(String(text).replace(/^\uFEFF/, '').trim()); } catch (e) { return 'Invalid JSON file.'; }
        if (!d || typeof d !== 'object') return 'Invalid backup.';
        let addedLocks = 0, addedRows = 0;

        mutateLocks(m => {
            const src = d.locks && typeof d.locks === 'object' ? d.locks : {};
            let n = 0;
            for (const k of Object.keys(src)) {
                if (++n > 5000) break;
                const v = src[k];
                if (typeof k !== 'string' || k.length > 400 || !v) continue;
                if (v.s !== 'completed' || !Number.isFinite(Number(v.ts))) continue;
                const rec = { s: v.s, ts: Number(v.ts), pk: normKey(String(v.pk || '').slice(0, 400)), h: String(v.h || '').slice(0, 200), d: Number(v.d) || 0 };
                if (!lockValid(rec)) continue;
                const nk = normKey(k);
                const ex = m[nk];
                const better = !ex ||
                    (ex.s !== 'completed' && rec.s === 'completed') ||
                    (ex.s === rec.s && rec.ts > ex.ts);
                if (better) { m[nk] = rec; addedLocks++; }
            }
        });

        mutateLog(a => {
            const ids = new Set(a.map(r => r.id));
            const src = Array.isArray(d.log) ? d.log.slice(0, 5000) : [];
            const now = Date.now();
            src.forEach(r => {
                if (!r || typeof r.id !== 'string' || ids.has(r.id)) return;
                if (!Number.isFinite(Number(r.ts)) || now - Number(r.ts) >= LOG_KEEP_MS) return;
                a.push({
                    id: r.id.slice(0, 40), ts: Number(r.ts),
                    start: Number.isFinite(Number(r.start)) ? Number(r.start) : null,
                    end: Number.isFinite(Number(r.end)) ? Number(r.end) : Number(r.ts),
                    durMs: typeof r.durMs === 'number' ? r.durMs : null,
                    link: String(r.link || '').slice(0, 1000),
                    linkKey: String(r.linkKey || '').slice(0, 400),
                    domain: String(r.domain || '').slice(0, 200),
                    projectKey: String(r.projectKey || '').slice(0, 400),
                    topic: String(r.topic || '').slice(0, 120),
                    topicKey: String(r.topicKey || '').slice(0, 400),
                    repeatKey: String(r.repeatKey || '').slice(0, 400),
                    altKeys: Array.isArray(r.altKeys) ? r.altKeys.slice(0, 10).map(x => String(x).slice(0, 400)) : [],
                    source: String(r.source || 'Imported').slice(0, 100),
                    status: String(r.status || 'Completed').slice(0, 100),
                    ld: (Number(r.ld) >= 1 && Number(r.ld) <= 30) ? Number(r.ld) : null
                });
                ids.add(r.id);
                addedRows++;
            });
        });
        registerMenu(true);
        return 'Merged. New locks: ' + addedLocks + ', new sheet rows: ' + addedRows + '.';
    }
    function importBackup() {
        try {
            if (!document.documentElement) throw new Error('no root');
            const hostEl = document.createElement('div');
            hostEl.style.cssText = 'all:initial;';
            const root = hostEl.attachShadow({ mode: 'closed' });
            const close = () => { try { hostEl.remove(); } catch (e) {} };

            const wrap = mk('div', 'position:fixed;top:0;left:0;width:100%;height:100%;background:rgba(0,0,0,.75);z-index:2147483647;display:flex;align-items:center;justify-content:center;font-family:sans-serif;padding:16px;box-sizing:border-box;');
            const card = mk('div', 'background:#fff;color:#111;padding:20px;border-radius:12px;max-width:520px;width:100%;box-sizing:border-box;max-height:95vh;overflow:auto;');
            card.appendChild(mk('h3', 'margin:0 0 12px;font-size:17px;color:#111;', '📤 Import backup'));

            card.appendChild(mk('div', 'font-size:13px;margin-bottom:6px;color:#111;', 'Option 1: choose the backup .json file (imports right away)'));
            const inp = document.createElement('input');
            inp.type = 'file';
            inp.accept = '.json,application/json,text/plain';
            inp.style.cssText = 'display:block;margin:0 0 14px;font-size:13px;max-width:100%;';
            card.appendChild(inp);

            card.appendChild(mk('div', 'font-size:13px;margin-bottom:6px;color:#111;', 'Option 2: open the .json file, copy everything and paste here'));
            const ta = document.createElement('textarea');
            ta.placeholder = '{ "v": 12, "locks": { ... }, "log": [ ... ] }';
            ta.style.cssText = 'width:100%;height:90px;box-sizing:border-box;font-size:12px;margin-bottom:8px;';
            card.appendChild(ta);

            const status = mk('div', 'font-size:13px;margin:8px 0 12px;min-height:18px;word-break:break-word;font-weight:600;color:#111;', '');
            const show = (msg) => {
                status.textContent = msg;
                status.style.color = /^Merged/.test(msg) ? '#0a7a35' : '#b02a37';
            };
            card.appendChild(status);

            inp.onchange = () => {
                const f = inp.files && inp.files[0];
                if (!f) return;
                const rd = new FileReader();
                rd.onload = () => show(importBackupText(String(rd.result)));
                rd.onerror = () => show('Could not read file.');
                rd.readAsText(f);
            };

            const row = mk('div', 'display:flex;gap:10px;justify-content:flex-end;flex-wrap:wrap;');
            const pasteBtn = mk('button', 'background:#1e7e34;color:#fff;border:none;padding:10px 16px;border-radius:6px;font-weight:bold;cursor:pointer;font-size:13px;', 'Import pasted text');
            pasteBtn.onclick = () => {
                const t = ta.value.trim();
                if (!t) { show('Paste the backup text first.'); return; }
                show(importBackupText(t));
            };
            const closeBtn = mk('button', 'background:#ddd;color:#000;border:none;padding:10px 16px;border-radius:6px;font-weight:bold;cursor:pointer;font-size:13px;', 'Close');
            closeBtn.onclick = close;
            row.appendChild(pasteBtn);
            row.appendChild(closeBtn);
            card.appendChild(row);

            wrap.appendChild(card);
            root.appendChild(wrap);
            document.documentElement.appendChild(hostEl);
        } catch (e) {
            const t = prompt('Paste backup JSON:');
            if (t) alert(importBackupText(t));
        }
    }

    /* =====================================================================
     * FINALIZE
     * ===================================================================== */
    function ownKeys(entry) {
        const all = (entry.keys || []).slice();
        const pk = entry.projectKey || '';
        if (pk) return all.filter(k => !k.startsWith('id::') || k === pk);
        const lastId = all.filter(k => k.startsWith('id::')).slice(-1);
        const lastLk = all.filter(k => k.startsWith('lk::')).slice(-1);
        return all.filter(k => !k.startsWith('id::') && !k.startsWith('lk::')).concat(lastId, lastLk);
    }
    /* v17.06: single-page / interview surveys (e.g. Loops app.useloops.com) have no question controls, so no session is ever created.
       Remember the page link anyway (kept fresh while the tab stays on the same survey path) so Lootwalls completed can log + lock it. */
    function saveLinkOnlySnapshot() {
        try {
            if (isLootLink(location.href) || !linkKeyFromUrl(location.href)) return;
            const pl = gGet('argon_lastsurvey_v1', null), n2 = Date.now();
            const seg = (u) => { try { return new URL(u).pathname.split('/').filter(Boolean).slice(0, 2).join('/').toLowerCase(); } catch (e) { return ''; } };
            if (pl && pl.id && pl.tabId === tabId && n2 - pl.ts < 3 * MIN) return;                       // never overwrite a real session snapshot
            if (pl && pl.tabId !== tabId && n2 - pl.ts < 3 * MIN) return;                                 // another tab's fresh snapshot: no guessing
            if (pl && !pl.id && pl.tabId === tabId && pl.host === host && pl.link && seg(pl.link) === seg(location.href) && n2 - pl.ts < 30 * MIN) {
                if (n2 - pl.ts > 5000) { pl.ts = n2; gSet('argon_lastsurvey_v1', pl); }                  // same survey: keep first link + start time, refresh ts
                return;
            }
            gSet('argon_lastsurvey_v1', { tabId: tabId, id: '', ts: n2, nk: 0, link: location.href, host: host, startedAt: n2 });
        } catch (e) {}
    }
    function finalizeCompleted(entry, source, lootHref) {
        const now = Date.now();
        let link = entry ? entry.link : (document.referrer || location.href);
        let ls = null;
        if (!entry) { try { ls = gGet('argon_lastsurvey_v1', null); if (!ls || !ls.link || now - ls.ts > 3 * MIN) ls = null; } catch (e) { ls = null; } if (ls) link = ls.link; }   // v16.93: no session -> use the last survey page seen (max 3h)
        link = stripUtStep(link);                              // v16.37: UserTesting ?step=screener/legal -> plain survey link
        const noSurveyLink = !link || isLootLink(link);        // v16.37: Lootwalls status page is not a survey link
        const row = {
            id: 'l_' + now.toString(36) + Math.random().toString(36).slice(2, 6),
            ts: now,
            start: entry ? entry.startedAt : (ls ? ls.startedAt : null),
            end: now,
            durMs: entry ? Math.max(1000, now - entry.startedAt) : (ls && ls.startedAt ? Math.max(1000, now - ls.startedAt) : null),
            link: link,
            linkKey: linkKeyFromUrl(link) || '',
            domain: entry ? (entry.firstHost || entry.host) : (ls ? ls.host : (referrerHost() || host)),   /* shows the survey's ENTRY domain (e.g. start.dig.one), not the last redirect host */
            projectKey: entry ? entry.projectKey : '',
            topic: entry ? (entry.topicTxt || '') : '',
            altKeys: [],
            source: source,
            status: 'Completed',
            ld: LOCK_DAYS
        };
        let keys = [];
        if (entry) {
            keys = ownKeys(entry);
            if (row.linkKey && !keys.includes(row.linkKey)) keys.push(row.linkKey);
            row.altKeys = keys.filter(k => !k.startsWith('qo::') && !k.startsWith('qq::') && !k.startsWith('ao::')).slice(0, 10);
            const tpks = keys.filter(k => k.startsWith('tp::'));
            tpks.slice().reverse().forEach(k => { if (!row.altKeys.includes(k)) row.altKeys.unshift(k); });
            const tpk = tpks[0] || '';
            row.topicKey = tpk;
            row.repeatKey = row.projectKey || row.linkKey || tpk || (row.altKeys[0] || '');
        }
        /* v16.92: Lootwalls completed but the survey link is unknown -> STILL add a row (empty link) so it shows in the sheet */
        if (ls) { row.source = (row.source || 'Lootwalls') + ' (survey link from last survey page)'; try { gSet('argon_lastsurvey_v1', null); } catch (e) {} }
        if (noSurveyLink) { row.link = ''; row.linkKey = ''; row.source = (row.source || 'Lootwalls') + ' (survey link not found - add by hand)'; }
        if (!entry && row.linkKey) row.repeatKey = row.linkKey;   // v17.06 (set BEFORE the row is saved)
        mutateLog(a => { a.push(row); });
        if (!entry && row.linkKey) { try { addLocks([row.linkKey], 'completed', now, '', row.domain); } catch (e) {} }   // v17.06: link-only survey is locked too
        if (entry) {
            addLocks(keys, 'completed', now, entry.projectKey, entry.host);
            freshSeenClear(keys.concat(entry.keys || []).concat(entry.projectKey ? [entry.projectKey] : []));   // v16.27: completed -> NEW-alert memory cleared
            removeEntry(entry);
        }
        gSet(LASTFINAL_KEY, { ts: now, id: row.id, lootHref: lootHref || '', keys: keys });
        try { gSet('argon_lastsurvey_v1', null); } catch (e) {}   // v16.96: this survey is done, forget its snapshot
        tabSet('lastq', undefined); tabSet('utgone', undefined);
        resetAttemptTimer();   // v16.77: completed -> next survey / next attempt starts its own timer
        tabSet('ov', undefined);
        tabSet('done', {
            href: location.href,
            projectKey: entry ? entry.projectKey : '',
            linkKey: row.linkKey || linkKeyFromUrl(location.href) || '',
            ts: now
        });
        return row;
    }

    /* =====================================================================
     * LOOTWALLS
     * ===================================================================== */
    /* v16.25: any lootwalls status page (not only /cint/), and status=complete / success too */
    const isLootStatusUrl = (u) => /lootwalls\.com\/[^?#]*status/.test(u) || (u.includes('lootwalls.com') && /[?&]status=/.test(u));
    /* v16.94: back to the v16.79 rule - ANY `status=completed` inside a Lootwalls status link counts (survey_status=completed too), wherever it sits in the link */
    const isLootCompletedUrl = (u) => isLootStatusUrl(u) && /status=(?:completed|complete|success|successful|approved)(?![a-z])/.test(u);

    function navType() {
        try {
            const n = performance.getEntriesByType('navigation')[0];
            return n ? n.type : '';
        } catch (e) { return ''; }
    }

    function recordLootwallsCompletion() {
        const href = location.href;
        const now = Date.now();
        /* v16.30: a status=completed page opened FROM the Lootwalls history/profile page is just an old entry being viewed - never a new completion */
        try { if (/lootwalls\.com\/(?:history|profile|account|offers?|surveys?)(?:[\/?#]|$)/i.test(decodeSafe(document.referrer || ''))) return { kind: 'ignored-history' }; } catch (e) {}
        const lf = gGet(LASTFINAL_KEY, null);
        let entry = pickFinalEntry(true);
        let usedSnap = false;
        /* v17.02: only a survey seen in the LAST 3 MINUTES (any tab) counts as the one that led here; survey duration does not matter */
        try { if (entry) { const lsx = gGet('argon_lastsurvey_v1', null); const seen = Math.max(entry.updatedAt || 0, (lsx && lsx.id === entry.id) ? (lsx.ts || 0) : 0); if (now - seen > 3 * MIN) entry = null; } } catch (e) {}
        if (!entry) {   // v16.96: live session gone -> use the saved snapshot of the last survey (max 3 hours)
            try { const ls0 = gGet('argon_lastsurvey_v1', null); if (ls0 && ls0.snap && ls0.snap.id && now - ls0.ts < 3 * MIN) { entry = Object.assign({}, ls0.snap, { updatedAt: ls0.ts }); usedSnap = true; } } catch (e) {}
        }
        const newerEntry = !!(lf && entry && entry.startedAt > lf.ts);
        const nt = navType();

        if (lf && lf.lootHref === href && !newerEntry && (nt === 'reload' || nt === 'back_forward' || (entry && entry.updatedAt <= lf.ts))) {   /* v17.01: a NEWER survey session = new completion, never 'already' */
            return { kind: 'already' };
        }

        if (lf && !lf.lootHref && now - lf.ts < 5 * MIN && !newerEntry) {
            let verifiedRow = null;
            mutateLog(a => {
                const row = a.find(r => r.id === lf.id);
                if (row) { row.source = 'Survey end + Lootwalls verified'; verifiedRow = row; }
            });
            if (verifiedRow) {
                lf.lootHref = href;
                gSet(LASTFINAL_KEY, lf);
                tabSet('done', {
                    href: href,
                    projectKey: verifiedRow.projectKey || '',
                    linkKey: verifiedRow.linkKey || '',
                    ts: now
                });
                return { kind: 'verified', row: verifiedRow };
            }
        }

        /* v16.91: reaching a Lootwalls completed page ALWAYS counts, any way, any delay (no time limit) */
        try { const es = gGet(ENDSEEN_KEY, null); if (es && entry && es.id === entry.id) gSet(ENDSEEN_KEY, null); } catch (e) {}
        if (entry) return { kind: 'saved', row: finalizeCompleted(entry, 'Lootwalls status=completed', href) };
        const rowU = finalizeCompleted(null, 'Lootwalls (no timer data)', href);
        return { kind: (rowU && rowU.link) ? 'saved' : 'unknown', row: rowU };   // v17.06: link found from the last survey page = saved
    }

    function handleLootwallsEnded(u) {
        const now = Date.now();
        const entry = pickFinalEntry();
        const lf = gGet(LASTFINAL_KEY, null);

        if (lf && !lf.lootHref && !lf.undone && now - lf.ts < 5 * MIN && !(entry && entry.startedAt > lf.ts)) {
            removeCompletedLocks(lf.keys, lf.ts);
            mutateLog(a => {
                const row = a.find(r => r.id === lf.id);
                if (row) { row.status = 'Disqualified (Lootwalls: not completed)'; row.source = 'Corrected by Lootwalls'; }
            });
            lf.undone = true;
            gSet(LASTFINAL_KEY, lf);
        }

        resetAttemptTimer();   // v16.77: Lootwalls says "not completed" -> the next try of this survey gets a fresh timer
        try { gSet('argon_lastsurvey_v1', null); } catch (e) {}   // v16.97: not completed -> forget the snapshot
        if (!entry) return;
        removeEntry(entry);
    }

    /* v16.90: ALWAYS-visible Lootwalls result (ignores QUIET_MODE) + saved for the menu "Last Lootwalls result" */
    const LOOTLAST_KEY = 'argon_lootlast_v1';
    function lootReport(kind, detail) {
        let ref = '';
        try { ref = document.referrer || ''; } catch (e) {}
        const rec = { ts: Date.now(), kind: kind, detail: detail || '', ref: ref.slice(0, 160), href: location.href.replace(/apikey=[^&]*/i, 'apiKey=…').slice(0, 200) };
        try { if (kind !== 'already') gSet(LOOTLAST_KEY, rec); } catch (e) {}   /* v17.01: 'already' must not overwrite the real last result */
        const show = () => {
            const root = document.documentElement;
            if (!root) { setTimeout(show, 200); return; }
            const d = document.createElement('div');
            d.style.cssText = 'position:fixed;top:12px;left:50%;transform:translateX(-50%);z-index:2147483647;max-width:90vw;background:' + (kind === 'saved' || kind === 'verified' ? '#146c43' : '#b02a37') + ';color:#fff;padding:12px 16px;border-radius:8px;font:14px/1.4 sans-serif;box-shadow:0 4px 14px rgba(0,0,0,.4)';
            d.textContent = 'Argon: ' + kind + (detail ? ' - ' + detail : '');
            root.appendChild(d);
            setTimeout(() => { try { d.remove(); } catch (e) {} }, 15000);
        };
        show();
    }
    function showLastLoot() {
        const r = gGet(LOOTLAST_KEY, null);
        if (!r) { alert('No Lootwalls completed page was handled by Argon in this browser yet.'); return; }
        alert('Last Lootwalls result:' + String.fromCharCode(10) + 'Time: ' + new Date(r.ts).toLocaleString() + String.fromCharCode(10) + 'Result: ' + r.kind + String.fromCharCode(10) + 'Detail: ' + r.detail + String.fromCharCode(10) + 'Came from: ' + (r.ref || '(empty referrer)') + String.fromCharCode(10) + 'Page: ' + r.href);
    }

    let lootWaitHref = '', lootWaitT0 = 0;
    function lootwallsTick() {
        if (!gateOpen) { try { const uu = decodeSafe(location.href).toLowerCase(); if (isLootStatusUrl(uu) && lootHandled !== location.href && Date.now() - (window.__argonT0 || (window.__argonT0 = Date.now())) > 8000) { lootHandled = location.href; lootReport('GATE CLOSED', 'script access is not active yet, nothing saved'); } } catch (e) {} return; }
        const href = location.href;
        const u = decodeSafe(href).toLowerCase();
        if (!isLootStatusUrl(u) || lootHandled === href) return;
        /* v16.95: the PAGE TEXT counts too: a Lootwalls status page that shows 'Survey Completed' is completed even if the link has no status=completed */
        let textDone = false;
        if (!isLootCompletedUrl(u)) {
            let pt = '';
            try { pt = clean((document.body && document.body.innerText) || '').toLowerCase().slice(0, 3000); } catch (e) {}
            if (/survey (?:has been )?completed|completed successfully|reward is being processed/.test(pt) && !/not completed|incomplete|not complete|disqualif|screen ?out|did not qualify/.test(pt)) textDone = true;
            else if (!/status=(?:pending|processing|review|wait)/.test(u)) {
                /* page text not loaded yet: wait up to 4 seconds before deciding 'not completed' */
                if (lootWaitHref !== href) { lootWaitHref = href; lootWaitT0 = Date.now(); }
                if (Date.now() - lootWaitT0 < 4000) return;
            }
        }
        lootHandled = href;
        if (isLootCompletedUrl(u) || textDone) {
            const res = recordLootwallsCompletion();
            dbg('lootwalls result', res);
            try { lootReport(res ? res.kind : 'none', res && res.kind === 'late' ? ('came ' + res.secs + 's after survey end, limit 2 min') : (res && res.row ? ('survey: ' + String(res.row.link || '').slice(0, 80)) : '')); } catch (e) {}
            try {
                if (res && res.kind === 'saved' && res.row) {
                    const row = res.row;
                    const fast = typeof row.durMs === 'number' && row.durMs < FAST_MS;
                    if (fast) showBanner('🔴 Completed TOO FAST (' + fmtDur(row.durMs) + ')', 'Under 12 minutes: reversal risk. Locked for ' + LOCK_DAYS + ' days (until ' + fmtDate(Date.now() + LOCK_MS) + ').', '#b02a37', 'negative');
                    else showBanner('✅ Completed & locked', (typeof row.durMs === 'number' ? 'Time ' + fmtDur(row.durMs) + '. ' : '') + 'Locked for ' + LOCK_DAYS + ' days (until ' + fmtDate(Date.now() + LOCK_MS) + ').', '#1e7e34', 'positive');
                } else if (res && res.kind === 'unknown') {
                    showBanner('⚠️ Completed, survey link not found', 'Lootwalls says completed but no survey session was found in this browser. Add the link to the sheet by hand.', '#b02a37', 'negative');
                } else if (res && res.kind === 'late') {
                    showBanner('⚠️ Not added', 'Lootwalls completed came ' + res.secs + 's after the survey ended (limit 2 min).', '#b02a37', 'negative');
                }
            } catch (e) {}
        } else if (!/status=(?:pending|processing|review|wait)/.test(u)) {
            handleLootwallsEnded(u);
        }
        registerMenu(true);
    }

    /* =====================================================================
     * VISIBILITY / DOM SCAN
     * ===================================================================== */
    function isVisible(el) {
        try {
            const view = el.ownerDocument.defaultView || window;
            let node = el, depth = 0;
            while (node && node.nodeType === 1 && depth++ < 16) {
                if (node.hidden || node.hasAttribute('inert') || node.getAttribute('aria-hidden') === 'true') return false;
                const cs = view.getComputedStyle(node);
                if (cs.display === 'none' || cs.visibility === 'hidden' || Number(cs.opacity) === 0) return false;
                node = node.parentElement;
            }
            const r = el.getBoundingClientRect();
            return r.width > 0 || r.height > 0;
        } catch (e) { return false; }
    }
    function isActiveControl(el) {
        if (el.disabled) return false;
        try { if (el.closest && el.closest('[role="search"], [role="searchbox"]')) return false; } catch (e) {}
        if (isVisible(el)) return true;
        try {
            if (el.labels && el.labels.length && Array.from(el.labels).some(isVisible)) return true;
            const lab = el.closest && el.closest('label');
            if (lab && isVisible(lab)) return true;
        } catch (e) {}
        return false;
    }
    function collectRoots() {
        const roots = [document];
        const seen = new Set(roots);
        for (let i = 0; i < roots.length && roots.length < 30; i++) {
            let all;
            try { all = roots[i].querySelectorAll('*'); } catch (e) { continue; }
            const cap = Math.min(all.length, 4000);
            for (let j = 0; j < cap; j++) {
                const n = all[j];
                let sub = null;
                if (n.shadowRoot) sub = n.shadowRoot;
                else if (n.tagName === 'IFRAME' || n.tagName === 'FRAME') {
                    try { const d = n.contentDocument; if (d && d.documentElement) sub = d; } catch (e) {}
                }
                if (sub && !seen.has(sub)) { seen.add(sub); roots.push(sub); }
            }
        }
        return roots;
    }
    function choiceModeOn() {
        if (isRouterDomain || hostIs('lootwalls.com')) return false;
        return CHOICE_HOSTS.some(hostIs) || CHOICE_URL_RE.test(location.pathname + ' ' + host);
    }
    /* v16.25: find groups of 2-12 clickable answer boxes (div/li/button...) that sit under a question, and mark them */
    function markChoiceButtons(roots) {
        let marked = 0;
        for (const r of roots) {
            let els;
            try { els = r.querySelectorAll('button, [role="button"], [role="option"], [role="listitem"], li, div, span, a, label, td'); } catch (e) { continue; }
            const view = (r.defaultView) || (r.ownerDocument && r.ownerDocument.defaultView) || window;
            const cands = [];
            const cap = Math.min(els.length, 1500);
            for (let i = 0; i < cap && cands.length < 60; i++) {
                const el = els[i];
                if (!el || el.disabled) continue;
                if (el.children && el.children.length > 4) continue;
                const t = clean(el.textContent);
                if (t.length < 1 || t.length > 80 || /^[\W_]*$/.test(t) || CHOICE_NAV_RE.test(t)) continue;
                const explicit = el.tagName === 'BUTTON' || /^(button|option|radio)$/i.test(el.getAttribute('role') || '');
                let ok = explicit;
                if (!ok) {
                    try {
                        const cs = view.getComputedStyle(el);
                        if (cs.cursor !== 'pointer') continue;
                        const pe = el.parentElement;
                        if (pe && view.getComputedStyle(pe).cursor === 'pointer') continue;   // only the outermost clickable box
                        ok = true;
                    } catch (e) { continue; }
                }
                try { if (el.closest('nav, header, footer, [role="navigation"], [role="menu"], [role="toolbar"], [role="banner"]')) continue; } catch (e) {}
                if (!isVisible(el)) continue;
                cands.push(el);
            }
            if (cands.length < 2) continue;
            const level = (el, n) => { let a = el; for (let i = 0; i < n && a; i++) a = a.parentElement; return a; };
            const counts = new Map();
            cands.forEach(el => { for (let n = 1; n <= 3; n++) { const a = level(el, n); if (a) counts.set(a, (counts.get(a) || 0) + 1); } });
            const groups = new Map();
            cands.forEach(el => {
                for (let n = 1; n <= 3; n++) {
                    const a = level(el, n);
                    const c = a ? counts.get(a) : 0;
                    if (c >= 2 && c <= 12) { if (!groups.has(a)) groups.set(a, []); groups.get(a).push(el); break; }
                }
            });
            groups.forEach((members, anc) => {
                if (members.length < 2 || marked >= 40) return;
                const texts = new Set(members.map(m => clean(m.textContent).toLowerCase()));
                if (texts.size < 2) return;
                let q = '';
                try { q = questionNearControl(members[0]); } catch (e) {}
                if (!q || !/[?\uFF1F\u061F]|select|choose|which|what|how|please|pick/i.test(q)) return;
                members.forEach(m => { if (!m.hasAttribute('data-argon-choice')) m.setAttribute('data-argon-choice', '1'); marked++; });
            });
        }
        return marked > 0;
    }
    function visibleControls(roots) {
        let out = visibleControlsBase(roots);
        if (!out.length && choiceModeOn()) {
            try { if (markChoiceButtons(roots)) out = visibleControlsBase(roots); } catch (e) { dbg('choice scan error', e); }
        }
        return out;
    }
    function visibleControlsBase(roots) {
        const out = [];
        for (const r of roots) {
            let els;
            try { els = r.querySelectorAll(CTRL_SEL); } catch (e) { continue; }
            for (const el of els) {
                if (isActiveControl(el)) { out.push(el); if (out.length >= 80) return out; }
            }
        }
        return out;
    }

    function iframeKeys() {
        const out = new Set();
        try {
            document.querySelectorAll('iframe[src]').forEach(f => {
                const src = f.src;
                if (!src || !/^https?:/i.test(src)) return;
                const r = f.getBoundingClientRect();
                if (r.width < IFRAME_MIN_W || r.height < IFRAME_MIN_H) return;
                const lk = linkKeyFromUrl(src);
                const pk = projectKeyFromHref(src);
                if (lk) out.add(lk);
                if (pk) out.add(pk);
            });
        } catch (e) {}
        return Array.from(out).slice(0, 6);
    }

    /* v16.6: profile / demographic questions never count as survey-identity
       fingerprints. Matched against the question text AND its container. */
    const PROFILE_Q_RE = /\b(?:how do you identify|which of the following (?:best )?describes your (?:working status|position|where you live)|position within your organization|people work at your company|work at your company|including yourself|highest completed level of education|level of education|currently live|do you live|in which (?:state|province|territory|region|county|country|city|area|part)\b|(?:state|province|region|county|country) or (?:territory|province|region|state|county)|where (?:do you|are you|did you) (?:live|reside|located|based|from)|(?:which|what) (?:state|province|region|county|country|city|territory)\b|your (?:state|province|region|county|country|territory|location)\b|select one option only|choose as many as you|check all that apply|please select one)\b/i;

    /* v16.49: answer OPTIONS of location questions (countries, UK nations, US states, CA/AU regions) are never a survey topic */
    const GEO_OPTION_RE = /^(?:(?:the )?(?:united kingdom|united states(?: of america)?|great britain|northern ireland|new zealand|south africa|south korea|north korea|hong kong|saudi arabia|new south wales|western australia|south australia|northern territory|australian capital territory|british columbia|new brunswick|nova scotia|prince edward island|newfoundland(?: and labrador)?|new hampshire|new jersey|new mexico|new york|north carolina|south carolina|north dakota|south dakota|west virginia|rhode island|district of columbia)|(?:england|scotland|wales|ireland|canada|australia|india|germany|france|spain|italy|mexico|brazil|japan|china|bangladesh|pakistan|nigeria|alabama|alaska|arizona|arkansas|california|colorado|connecticut|delaware|florida|georgia|hawaii|idaho|illinois|indiana|iowa|kansas|kentucky|louisiana|maine|maryland|massachusetts|michigan|minnesota|mississippi|missouri|montana|nebraska|nevada|ohio|oklahoma|oregon|pennsylvania|tennessee|texas|utah|vermont|virginia|washington|wisconsin|wyoming|ontario|quebec|alberta|manitoba|saskatchewan|victoria|queensland|tasmania)(?: and (?:wales|ireland|england|scotland))?)(?: and (?:northern ireland|ireland|wales|scotland|england))?$/i;
    function isGenericQuestion(q) {
        return /\b(?:immediate family|family members?|work(?:s|ed|ing)? (?:for|in|within|at)|(?:fields?|types?) of compan(?:y|ies)|industr(?:y|ies)|employer|your (?:current )?(?:job|profession)|which of the following (?:best )?describes you|your age|how old|age group|age range|year of birth|date of birth|birth ?day|gender|are you (?:a )?(?:male|female)|sex|zip|postal|post ?code|marital|household income|annual income|income|ethnic\w*|race|education|employ\w*|occupation|number of (?:people|adults|children)|household|children|country|state (?:do you|of) (?:live|reside)|i agree|consent|terms (?:and|&) conditions|privacy|attention check|captcha|are you human|driver['\u2019]?s? licen[sc]e|registered to vote|which county|how many people (?:currently )?live|fill in the following number|type in the number|enter the (?:number|code)|please (?:select|choose) [^?.]*(?:drop-?down|from the list)|drop-?down (?:below|menu)|click next|thoughtful|commit to providing|data quality|select one for each)\b/i.test(q) ||
               /বয়স|লিঙ্গ|জেন্ডার|পোস্টাল|আয়|শিক্ষা|পেশা|বৈবাহিক/.test(q) ||
               PROFILE_Q_RE.test(q);
    }
    function containerGeneric(c) {
        try {
            const t = clean((c && (c.innerText || c.textContent)) || '').slice(0, 250);
            return !!t && isGenericQuestion(t);
        } catch (e) { return false; }
    }
    function normalizeQuestion(q) {
        return clean(q)
            .replace(/^(?:q(?:uestion)?\s*\d+|\d+)[\.\)\:\-\s]+/i, '')
            .replace(/\b\d+\s*(?:\/|of|out of)\s*\d+\b/gi, '')
            .trim();
    }

    const STOP_CAPS = new Set(['please', 'which', 'what', 'how', 'when', 'where', 'who', 'why', 'thinking', 'based', 'have', 'are', 'does', 'did', 'would', 'will', 'the', 'you', 'your', 'select', 'choose', 'about', 'thank', 'thanks', 'yes', 'not', 'sure', 'none', 'other', 'some', 'any', 'all', 'each', 'one',
        'monday', 'tuesday', 'wednesday', 'thursday', 'friday', 'saturday', 'sunday', 'january', 'february', 'march', 'april', 'june', 'july', 'august', 'september', 'october', 'november', 'december',
        'english', 'american', 'united', 'states', 'next', 'back', 'continue', 'required', 'question', 'survey', 'following', 'here', 'there', 'this', 'that', 'many', 'much', 'more', 'most', 'less', 'least', 'very', 'extremely', 'slightly', 'moderately', 'never', 'rarely', 'sometimes', 'often', 'always']);
    function entityTokens(q) {
        const out = new Set();
        const re = /[A-Za-z][A-Za-z0-9&'\u2019-]*/g;
        let m, n = 0;
        while ((m = re.exec(q)) && n++ < 80) {
            const w = m[0];
            if (w.length < 3) continue;
            const lw = w.toLowerCase();
            if (STOP_CAPS.has(lw)) continue;
            const innerUpper = /[A-Z]/.test(w.slice(1));
            const cap = /^[A-Z]/.test(w);
            if (!cap && !innerUpper) continue;
            if (!innerUpper) {
                const before = q.slice(0, m.index).trimEnd();
                if (!before || /[.?!:;]$/.test(before)) continue;
            }
            out.add(lw);
        }
        return out;
    }

    function explicitQuestionElements(roots, cap) {
        const out = [];
        const seen = new Set();
        for (const r of roots) {
            for (const sel of QUESTION_SELECTORS) {
                let els;
                try { els = r.querySelectorAll(sel); } catch (e) { continue; }
                for (const el of els) {
                    if (!el || seen.has(el) || !isVisible(el)) continue;
                    seen.add(el);
                    const len = (el.textContent || '').length;
                    if (len >= 15 && len <= 800) out.push(el);
                    if (out.length >= (cap || MAX_QUESTION_CANDIDATES)) return out;
                }
            }
        }
        return out;
    }
    function questionNearControl(ctrl) {
        let el = ctrl.parentElement, fallback = '';
        for (let i = 0; i < 8 && el; i++, el = el.parentElement) {
            if (el === el.ownerDocument.body || el === el.ownerDocument.documentElement) break;
            if ((el.textContent || '').length > 1200) break;
            const text = (el.innerText || '').trim();
            if (text.length < 20 || text.length > 900) continue;
            const lines = text.split(/\n+/).map(clean).filter(l => l.length >= 12 && l.length <= 500);
            const withQ = lines.find(l => /[?\uFF1F\u061F]/.test(l));
            if (withQ) return withQ;
            if (!fallback) fallback = lines.find(l => l.length >= 25) || '';
        }
        return fallback;
    }
    function pageSignature(roots, ctrls) {
        if (!ctrls.length) return '';
        let t = '';
        try {
            const els = explicitQuestionElements(roots, 3);
            if (els.length) t = clean(els[0].innerText || els[0].textContent);
        } catch (e) {}
        if (!t) { try { t = questionNearControl(ctrls[0]); } catch (e) {} }
        t = normalizeForHash(normalizeQuestion(t || '')).slice(0, 300);
        return t.length >= 8 ? hashStr(t, 5) : '';
    }
    function questionContainerFor(el) {
        const parent = el.parentElement;
        if (!parent) return el;
        try {
            const c = parent.closest(CONTAINER_SEL);
            if (c && (c.textContent || '').length <= 1400) return c;
        } catch (e) {}
        let node = parent;
        for (let i = 0; i < 4 && node; i++, node = node.parentElement) {
            if ((node.textContent || '').length > 1400) break;
            let n = 0;
            try { n = node.querySelectorAll(CTRL_SEL).length; } catch (e) {}
            if (n > 0 && n <= 12) return node;
        }
        return parent;
    }
    function collectLabels(container) {
        const set = new Set();
        if (!container || !container.querySelectorAll) return [];
        let els;
        try { els = container.querySelectorAll(LABEL_SEL); } catch (e) { return []; }
        for (const el of els) {
            const t = clean((el.getAttribute && el.getAttribute('aria-label')) || el.textContent);
            if (t.length >= 2 && t.length <= 100) set.add(normalizeForHash(t));
            if (set.size >= 16) break;
        }
        return Array.from(set).sort();
    }
    function makeQuestionFingerprint(q, container) {
        q = normalizeQuestion(q);
        if (q.length < 15 || q.length > 600) return null;
        if (q.length < 120 && isGenericQuestion(q)) return null;
        if (container && q.length < 200 && containerGeneric(container)) return null;
        const qNorm = normalizeForHash(q);
        if (qNorm.length < 15) return null;
        const labels = collectLabels(container);
        const combo = normalizeForHash(qNorm + ' :: ' + labels.join(' | '));
        if (combo.length < 25) return null;
        const fp2 = (qNorm.length >= 40 || (IS_UT && qNorm.length >= 25)) ? 'qq::' + hashStr(qNorm, 7) : '';
        const top = qNorm.length >= 30 && entityTokens(q).size >= 1 && !isGenericQuestion(q);
        const anc = top && qNorm.length >= FAST_MIN_QLEN && labels.length >= FAST_REQUIRE_LABELS;
        return { fp: 'qo::' + hashStr(combo), fp2: fp2, question: q, top: top, anc: anc };
    }

    /* ---------- DEEP SCAN helpers ---------- */
    function containerHasControl(c) {
        if (!c || !c.querySelectorAll) return false;
        try {
            const els = c.querySelectorAll(CTRL_SEL);
            let n = 0;
            for (const el of els) {
                if (isActiveControl(el)) return true;
                if (++n >= 20) break;
            }
        } catch (e) {}
        return false;
    }
    function deepQuestionElements(roots) {
        const out = [];
        const seen = new Set();
        for (const r of roots) {
            for (const sel of DEEP_QUESTION_SELECTORS) {
                let els;
                try { els = r.querySelectorAll(sel); } catch (e) { continue; }
                for (const el of els) {
                    if (!el || seen.has(el)) continue;
                    seen.add(el);
                    const len = (el.textContent || '').length;
                    if (len < 15 || len > 800 || !isVisible(el)) continue;
                    out.push(el);
                    if (out.length >= MAX_DEEP_CANDIDATES) return out;
                }
            }
        }
        return out;
    }
    function questionBeforeTable(t) {
        let el = t;
        for (let up = 0; up < 4 && el; up++, el = el.parentElement) {
            let sib = el.previousElementSibling, k = 0;
            while (sib && k++ < 3) {
                const txt = clean(sib.innerText || sib.textContent);
                if (txt.length >= 15 && txt.length <= 500) return txt;
                sib = sib.previousElementSibling;
            }
        }
        return '';
    }
    function gridFingerprints(roots) {
        const out = [];
        let nt = 0;
        for (const r of roots) {
            let tbls;
            try { tbls = r.querySelectorAll('table, [role="grid"], [role="table"]'); } catch (e) { continue; }
            for (const t of tbls) {
                if (++nt > MAX_GRID_TABLES) return out;
                if (!isVisible(t)) continue;
                let ctl;
                try { ctl = Array.from(t.querySelectorAll(CTRL_SEL)).filter(isActiveControl); } catch (e) { continue; }
                if (ctl.length < 2) continue;

                const cap = t.querySelector('caption');
                let qRaw = cap ? clean(cap.textContent) : '';
                if (qRaw.length < 15) qRaw = questionBeforeTable(t);
                const q = normalizeQuestion(qRaw);
                const qNorm = q.length >= 15 ? normalizeForHash(q) : '';

                const cols = [], stmtsRaw = [], stmts = [];
                let rows;
                try { rows = Array.from(t.querySelectorAll('tr, [role="row"]')).slice(0, MAX_GRID_ROWS); } catch (e) { continue; }
                for (const tr of rows) {
                    let hasCtl = false;
                    try { hasCtl = !!tr.querySelector(CTRL_SEL); } catch (e) {}
                    if (!hasCtl) {
                        try {
                            tr.querySelectorAll('th, [role="columnheader"]').forEach(h => {
                                const x = clean(h.innerText || h.textContent);
                                if (x.length >= 1 && x.length <= 80) cols.push(normalizeForHash(x));
                            });
                        } catch (e) {}
                        continue;
                    }
                    let head = null;
                    try { head = tr.querySelector('th, [role="rowheader"], td:first-child, [role="gridcell"]:first-child'); } catch (e) {}
                    const txt = head ? clean(head.innerText || head.textContent) : '';
                    if (txt.length >= 8 && txt.length <= 200) {
                        const n = normalizeForHash(txt);
                        if (n.length >= 8 && !stmts.includes(n)) { stmts.push(n); stmtsRaw.push(txt); }
                    }
                }
                if (!stmts.length) continue;

                const colsU = Array.from(new Set(cols)).sort();
                const sorted = stmts.slice().sort();
                const joined = sorted.join(' | ');
                if (joined.length < 30 && qNorm.length < 15) continue;

                const combo = normalizeForHash(qNorm + ' :: ' + colsU.join(' | ') + ' :: ' + joined);
                if (combo.length >= 25) {
                    const topTxt = (q + ' ' + stmtsRaw.join(' ')).slice(0, 1500);
                    out.push({
                        fp: 'qo::' + hashStr(combo),
                        fp2: joined.length >= 40 ? 'qq::' + hashStr(joined, 7) : '',
                        question: q || stmtsRaw[0],
                        top: entityTokens(topTxt).size >= 1 && !isGenericQuestion(topTxt.slice(0, 300)),
                        anc: false
                    });
                }
                let ps = 0;
                for (let i = 0; i < stmtsRaw.length && ps < MAX_GRID_STATEMENTS; i++) {
                    const raw = stmtsRaw[i];
                    if (raw.length < 25 || isGenericQuestion(raw)) continue;
                    const sn = normalizeForHash(raw);
                    const c2 = normalizeForHash(qNorm + ' :: ' + sn);
                    if (c2.length < 25) continue;
                    ps++;
                    out.push({
                        fp: 'qo::' + hashStr(c2),
                        fp2: sn.length >= 40 ? 'qq::' + hashStr(sn, 7) : '',
                        question: raw,
                        top: entityTokens(raw).size >= 1,
                        anc: false
                    });
                }
            }
        }
        return out;
    }

    const SCALE_RE = /\b(?:strongly|agree|disagree|neutral|likely|unlikely|satisfied|dissatisfied|never|rarely|sometimes|often|always|extremely|very|somewhat|slightly|yes|no|none|other|prefer not)\b/;
    function optionFingerprints(ctrls) {
        const out = [];
        const seenC = new Set(), seenFp = new Set();
        let n = 0;
        for (const ctrl of ctrls) {
            if (n >= MAX_OPTION_SETS) break;
            let c;
            try { c = questionContainerFor(ctrl); } catch (e) { continue; }
            if (!c || seenC.has(c)) continue;
            seenC.add(c);
            if (containerGeneric(c)) continue;
            const labels = collectLabels(c);
            if (labels.length < 3) continue;
            const joined = labels.join(' | ');
            if (joined.length < 30) continue;
            if (labels.filter(l => SCALE_RE.test(l)).length * 2 >= labels.length) continue;
            if (labels.every(l => /^\d+$/.test(l))) continue;
            const fp = 'ao::' + hashStr(joined, 11);
            if (seenFp.has(fp)) continue;
            seenFp.add(fp);
            n++;
            out.push({ fp: fp, fp2: '', question: joined.slice(0, 100), top: false, anc: false, deep: true, kind: 'o' });
        }
        return out;
    }
    function deepPageKeys() {
        const out = new Set();
        const add = (u) => {
            try {
                if (!u || !/^https?:/i.test(u)) return;
                const lk = linkKeyFromUrl(u), pk = projectKeyFromHref(u);
                if (lk) out.add(lk);
                if (pk) out.add(pk);
            } catch (e) {}
        };
        try { const c = document.querySelector('link[rel="canonical"]'); if (c) add(c.href); } catch (e) {}
        try { const m = document.querySelector('meta[property="og:url"]'); if (m) add(m.getAttribute('content')); } catch (e) {}
        try { document.querySelectorAll('form[action]').forEach((f, i) => { if (i < 5) add(f.action); }); } catch (e) {}
        return Array.from(out).slice(0, 6);
    }

    /* v16.25: for button-only surveys the question header is the same on many cards (e.g. (see CHANGELOG.txt) */
    function choiceFingerprints(roots) {
        const out = [], seenBox = new Set();
        for (const r of roots) {
            let els;
            try { els = r.querySelectorAll('[data-argon-choice]'); } catch (e) { continue; }
            for (const el of els) {
                if (!isVisible(el)) continue;
                let box = null;
                for (let i = 0, n = el.parentElement; i < 8 && n; i++, n = n.parentElement) {
                    if (n === n.ownerDocument.body || n === n.ownerDocument.documentElement) break;
                    const t = (n.innerText || '').trim();
                    if (t.length > 900) break;
                    if (t.length >= 30) box = n;
                }
                if (!box || seenBox.has(box)) continue;
                seenBox.add(box);
                const lab = new Set();
                try { box.querySelectorAll('[data-argon-choice]').forEach(m => lab.add(clean(m.textContent).toLowerCase())); } catch (e) {}
                const lines = (box.innerText || '').split(/\n+/).map(clean).filter(l => {
                    if (!l) return false;
                    const ll = l.toLowerCase();
                    if (lab.has(ll) || CHOICE_NAV_RE.test(l)) return false;
                    if (/^\d+\s*(?:\/|of)\s*\d+$/.test(l)) return false;
                    if (/^(?:select|choose|pick|check)\b[^.?!]{0,40}[.:]?$/i.test(l)) return false;
                    return true;
                });
                const q = lines.join(' ').slice(0, 450);
                const it = makeQuestionFingerprint(q, box);
                if (it) { it.kind = 'q'; out.push(it); }
            }
        }
        return out;
    }

    function scanQuestions(roots, ctrls, deep) {
        if (pathExcluded() || !ctrls.length || isRouterDomain) return [];
        const maxFp = deep ? MAX_FINGERPRINTS_DEEP : MAX_FINGERPRINTS_PER_PAGE;
        const maxCand = deep ? MAX_CANDIDATES_DEEP : MAX_QUESTION_CANDIDATES;
        const maxCtl = deep ? MAX_FALLBACK_DEEP : MAX_FALLBACK_CONTROLS;
        const out = [];
        const seenFp = new Set();
        const usedC = new Set();
        const addItem = (item, kind) => {
            if (!item || seenFp.has(item.fp)) return;
            seenFp.add(item.fp);
            if (kind) item.kind = kind;
            out.push(item);
        };
        for (const el of explicitQuestionElements(roots, maxCand)) {
            const c = questionContainerFor(el);
            const it = makeQuestionFingerprint(clean(el.innerText || el.textContent), c);
            if (it) usedC.add(c);
            addItem(it, 'q');
            if (out.length >= maxFp) break;
        }
        if (out.length < maxFp) {
            const doneParents = new Set();
            let used = 0;
            for (const ctrl of ctrls) {
                if (used >= maxCtl || out.length >= maxFp) break;
                const par = ctrl.parentElement;
                if (par && doneParents.has(par)) continue;
                if (par) doneParents.add(par);
                used++;
                const q = questionNearControl(ctrl);
                if (!q) continue;
                const c = questionContainerFor(ctrl);
                const it = makeQuestionFingerprint(q, c);
                if (it) usedC.add(c);
                addItem(it, 'q');
            }
        }

        try { choiceFingerprints(roots).forEach(it => addItem(it, 'q')); } catch (e) { dbg('choice fp error', e); }

        if (DEEP_SCAN && deep) {
            let extra = 0;
            const addDeep = (item, kind) => {
                if (!item || seenFp.has(item.fp) || extra >= MAX_DEEP_EXTRA) return;
                item.deep = true;
                addItem(item, kind);
                extra++;
            };
            try {
                for (const el of deepQuestionElements(roots)) {
                    if (extra >= MAX_DEEP_EXTRA) break;
                    const c = questionContainerFor(el);
                    if (usedC.has(c) || !containerHasControl(c)) continue;
                    addDeep(makeQuestionFingerprint(clean(el.innerText || el.textContent), c), 'h');
                }
            } catch (e) { dbg('deep heading scan error', e); }
            try {
                gridFingerprints(roots).forEach(it => addDeep(it, 'g'));
            } catch (e) { dbg('deep grid scan error', e); }
            try {
                optionFingerprints(ctrls).forEach(it => addItem(it, 'o'));
            } catch (e) { dbg('deep option scan error', e); }
        }
        return out;
    }

    /* ---------- terminal (end page) detection ---------- */
    const DQ_URL = /(?:[?&\/_\-=])(screenout|screen_out|screen-out|disqualif\w*|quotafull|quota_full|overquota|terminate)(?:[&\/_\-=.]|$)/i;
    const OK_URL = /(?:[?&\/_\-=])(status=completed|status=complete|survey_complete|surveycomplete|end=complete|completed=true|result=complete|complete=1|is_complete=true)(?:[&\/_\-=]|$)/i;
    const DQ_TEXT = /(?:unfortunately|you (?:did not|didn't|do not|don't) qualify|you (?:are|were) not eligible|you have been disqualified|did not qualify for this survey|screened out|quota (?:is )?full|quota has been met|survey is (?:now )?closed|no longer accepting)/i;
    const OK_PHRASES = [
        'thank you for completing', 'thanks for completing', 'your response has been recorded',
        'your responses have been recorded', 'successfully completed the survey',
        'you have completed the survey', 'survey is complete', 'survey completed',
        'you have successfully completed', 'survey has been completed',
        'your answers have been saved',
        /* v16.57: common end-screen wording of interview / AI-moderated tools (e.g. Loops: app.useloops.com) */
        'thank you for participating', 'thanks for participating', 'thank you for your participation',
        'thank you for taking part', 'thanks for taking part', 'interview is complete', 'interview has ended',
        'interview is now complete', 'you have finished the', 'you have finished this', 'your submission has been received',
        'your responses have been submitted', 'your response has been submitted', 'all done! thank you', "you're all done"
    ];
    function detectTerminal(ctrls) {
        if (ctrls.length || !document.body) return null;
        if (Date.now() - pageEnterTime < 2000) return null;
        const u = location.href.toLowerCase();
        if (DQ_URL.test(u)) return 'dq';
        if (OK_URL.test(u)) return 'completed';
        const t = clean(document.body.innerText || '').toLowerCase();
        if (t.length < 10 || t.length > MAX_SIGNAL_TEXT) return null;
        if (DQ_TEXT.test(t)) return 'dq';
        if (OK_PHRASES.some(p => t.includes(p))) return 'completed';
        return null;
    }

    /* =====================================================================
     * ACTIVE SESSION
     * ===================================================================== */
    function addKey(e, k, sig) {
        if (!k || e.keys.includes(k)) return false;
        e.keys.push(k);
        if (sig) e.pageOf[k] = sig;
        if (e.keys.length > MAX_KEYS) {
            const drop = e.keys.shift();
            delete e.pageOf[drop];
            if (e.qq) delete e.qq[drop];
            if (e.top) delete e.top[drop];
            if (e.anc) delete e.anc[drop];
        }
        return true;
    }
    function qCountOf(e) { return e.keys.filter(k => k.startsWith('qo::')).length; }
    function qCountAll(e) { return qCountOf(e) + (Number(e.p1n) || 0); }
    function freshReady(e) {
        if (!e) return false;
        if (SKIP_FIRST_PAGE && e.past1 === false) return false;
        const q = qCountOf(e);
        return q >= MIN_PAGE2_FOR_FRESH;
    }

    function deepWanted(e) { return !!(DEEP_SCAN && e && e.past1 === true && !e.fresh); }

    function touchEntry(projKey, linkKey, fps, ik, psig, noCtrl) {
        let result = null;
        mutateActive(list => {
            const now = Date.now();
            let e = list.find(x => x.tabId === tabId);

            if (e && (now - e.updatedAt > IDLE_MS ||
                (projKey && e.projectKey && e.host === host && e.projectKey !== projKey) ||
                (e.host !== host && now - e.updatedAt > HOST_GAP_MS) ||
                /* v17.04: survey A screened out -> router page (Ovation "Screened", Samplicio RelevantID ...) -> survey B on ANOTHER host in the same tab = a NEW survey, never the old session (else the sheet got survey A's link) */
                (e.host !== host && ((e.routerAt && e.routerAt > e.updatedAt) || (document.referrer && hostInList(referrerHost(), ROUTER_DOMAINS)))))) {
                list = list.filter(x => x.id !== e.id);
                e = null;
                tabSet('ov', undefined);
            }

            let changed = false;
            if (!e) {
                const ref = referrerHost();
                const cands = ref ? list
                    .filter(x => x.tabId !== tabId && x.host !== host && x.host === ref && now - x.updatedAt < ADOPT_MS)
                    .sort((a, b) => b.updatedAt - a.updatedAt) : [];
                if (cands[0]) {
                    e = cands[0];
                    e.tabId = tabId;
                } else {
                    const fs = tabGet('fs');
                    const startedAt = (fs && fs.host === host && now - fs.seen < IDLE_MS && fs.ts <= now) ? fs.ts : now;
                    e = {
                        id: 's_' + now.toString(36) + Math.random().toString(36).slice(2, 6),
                        tabId: tabId, host: host, firstHost: host, link: location.href,
                        startedAt: startedAt, updatedAt: now,
                        projectKey: '', keys: [], pageOf: {}, qq: {}, top: {}, anc: {}, fresh: false,
                        topicTxt: '',
                        past1: !SKIP_FIRST_PAGE, p1: {}, p1n: 0, p1href: '', p1sig: ''
                    };
                    list.push(e);
                }
                changed = true;
            }
            if (!e.qq) e.qq = {};
            if (!e.top) e.top = {};
            if (!e.anc) e.anc = {};

            /* v16.65: topic hosts - the repeat check looks ONLY at the first DIG_LEARN_PAGES pages of the survey. (see CHANGELOG.txt) */
            let digLate = false;
            if (IS_DIG) {
                if (!e.lp) e.lp = {};
                const lpid = psig || (fps.length ? fps[0].fp : '') || pageBase();
                if (!e.lp[lpid]) {
                    if (noCtrl || Object.keys(e.lp).length >= DIG_LEARN_PAGES) digLate = true;
                    else { e.lp[lpid] = 1; changed = true; }
                }
            }

            if (e.host !== host) { e.host = host; changed = true; }
            if (projKey) {
                e.projectKey = projKey;
                if (addKey(e, projKey, '')) changed = true;
            }
            if (linkKey && addKey(e, linkKey, '')) changed = true;
            (ik || []).forEach(k => { if (addKey(e, k, '')) changed = true; });

            /* v16.18: GENERIC topic = phrases that keep coming back across the pages of this survey */
            if (!e.tp) {
                e.tp = {};
                e.topics = [];
                e.topicTxt = '';
                e.keys = e.keys.filter(k => !k.startsWith('tp::'));   // drop older single-topic keys (could be wrong)
                changed = true;
            }
            const tpid = psig || pageBase();
            if (e.tpPid !== tpid) { e.tpPid = tpid; e.tpTry = 0; }
            let tpSkip = false;
            let cur = null;
            if (e.tpDone || digLate) tpSkip = true;                        // 4 real pages already saved: topic is frozen (v16.65: also late / control-less pages)
            else {
                cur = topicCandidates();
                const useful = Object.keys(cur).some(k => cur[k].s >= 2);
                if (!e.tp[tpid]) {
                    if (!useful) tpSkip = true;                            // profile-only / intro / blank page: not saved, not counted
                    else if (Object.keys(e.tp).length >= TOPIC_PAGES) { e.tpDone = true; tpSkip = true; changed = true; }
                }
            }
            if (!tpSkip && (e.tpTry || 0) < 3) {
                e.tpTry = (e.tpTry || 0) + 1;
                changed = true;
                if (!cur) cur = topicCandidates();
                e.tp[tpid] = Object.keys(cur).map(k => [cur[k].t, cur[k].s])
                    .sort((x, y) => y[1] - x[1] || y[0].length - x[0].length).slice(0, IS_DIG ? 16 : 8);   // v16.52: topic hosts keep 16 phrases per page
                const tpids = Object.keys(e.tp);
                if (tpids.length > 20) delete e.tp[tpids[0]];
                const tot = {};
                Object.keys(e.tp).forEach(pk => e.tp[pk].forEach(pr => {
                    const k = normalizeForHash(pr[0]);
                    if (!tot[k]) tot[k] = { k: k, t: pr[0], s: 0 };
                    tot[k].s += pr[1];
                }));
                const minTopicScore = Object.keys(e.tp).length <= 1 ? 1 : 2;   // v16.40: 1-page survey -> use what the page gives
                const ranked = Object.keys(tot).map(k => tot[k]).filter(x => x.s >= minTopicScore)
                    .sort((x, y) => y.s - x.s || y.k.length - x.k.length);
                const chosen = [];
                for (const c of ranked) {
                    if (chosen.some(x => x.k.includes(c.k))) continue;   // skip a phrase that is inside a better one
                    chosen.push(c);
                    if (chosen.length >= (IS_DIG ? 10 : 5)) break;   // v16.52: topic hosts (Upside, ShopperMX, nsv.netr.jp, UserTesting participant) keep up to 10 topic keys
                }
                const newKeys = chosen.map(c => topicKeyFromText(c.t));
                /* v16.79: surveys saved BEFORE the topic-canon formula (old seed-13 keys) never matched the new keys, so a repeat was missed. (see CHANGELOG.txt) */
                const legacyKeys = IS_DIG ? chosen.map(c => 'tp::' + hashStr(normalizeForHash(clean(c.t)).slice(0, 120), 13)) : [];
                const allTp = newKeys.concat(legacyKeys);
                e.keys = e.keys.filter(k => !k.startsWith('tp::') || allTp.includes(k));
                allTp.forEach(k => addKey(e, k, ''));
                e.topics = chosen.slice(0, IS_DIG ? 6 : 3).map(c => c.t);
                e.topicTxt = e.topics.join(' \u2022 ').slice(0, IS_DIG ? 200 : 120);
            }

            let usable = fps;
            if (e.past1 === undefined) {
                e.past1 = true;
                changed = true;
            } else if (!e.past1) {
                if (!e.p1) e.p1 = {};
                const base = pageBase();
                const hasP1 = !!e.p1sig || Object.keys(e.p1).length > 0;
                if (!hasP1) {
                    if (psig || fps.length) {
                        e.p1sig = psig || '';
                        fps.forEach(it => { if (Object.keys(e.p1).length < MAX_P1_FPS) e.p1[it.fp] = 1; });
                        e.p1n = Math.max(Object.keys(e.p1).length, 1);
                        e.p1href = base;
                        changed = true;
                    } else {
                        /* v15.8: page 1 produced no fingerprint and no page signature (e.g. (see CHANGELOG.txt) */
                        if (!e.p1wait) { e.p1wait = now; e.p1base = base; changed = true; }
                        else if (now - e.p1wait > 90 * 1000 || base !== e.p1base) {
                            changed = true;
                            e.past1 = true;
                        }
                    }
                    usable = [];
                } else {
                    let moved;
                    if (e.p1sig) {
                        moved = psig ? psig !== e.p1sig : false;
                        if (!moved && base !== e.p1href) { e.p1href = base; changed = true; }
                    } else if (fps.length > 0) {
                        const overlap = fps.some(it => e.p1[it.fp]);
                        moved = !overlap;
                        if (!moved && base !== e.p1href) { e.p1href = base; changed = true; }
                    } else {
                        moved = base !== e.p1href;
                    }
                    if (moved) {
                        e.past1 = true;
                        changed = true;
                        usable = fps.filter(it => !e.p1[it.fp]);
                    } else {
                        fps.forEach(it => {
                            if (!e.p1[it.fp] && Object.keys(e.p1).length < MAX_P1_FPS) { e.p1[it.fp] = 1; changed = true; }
                        });
                        e.p1n = Math.max(Object.keys(e.p1).length, 1);
                        usable = [];
                    }
                }
            } else if (!e.p1full && (e.p1sig || (e.p1 && Object.keys(e.p1).length))) {
                const p1m = e.p1 || {};
                if (psig && e.p1sig && psig === e.p1sig) usable = [];
                else {
                    const backOnP1 = fps.some(it => !it.deep && p1m[it.fp]);
                    usable = backOnP1 ? fps.filter(it => !it.deep && !p1m[it.fp]) : fps.filter(it => !p1m[it.fp]);
                }
            }

            /* v16.8: single-page survey. Page 1 already holds P1_FULL_MIN+ real questions, so it is
               not just a consent/screener page: stop skipping it and use its questions. */
            if (e.past1 === false && !e.p1full) {
                const nq = Object.keys(e.p1 || {}).filter(k => k.startsWith("qo::")).length;
                if (nq >= P1_FULL_MIN) { e.past1 = true; e.p1full = true; usable = fps; changed = true; }
            }
            if (digLate) usable = [];   // v16.65: late / control-less page on a topic host: no question keys
            const sig = usable.length ? usable[0].fp : '';
            usable.forEach(it => {
                if (addKey(e, it.fp, sig)) changed = true;
                if (it.top && !e.top[it.fp]) { e.top[it.fp] = 1; changed = true; }
                if (it.anc && !e.anc[it.fp]) { e.anc[it.fp] = 1; changed = true; }
                if (it.fp2) {
                    if (addKey(e, it.fp2, '')) changed = true;
                    if (e.qq[it.fp] !== it.fp2) { e.qq[it.fp] = it.fp2; changed = true; }
                }
            });

            result = e;
            if (changed || now - e.updatedAt > 15000) {
                e.updatedAt = now;
                return list;
            }
            return null;
        });
        return result;
    }
    function saveEntryFlags(entry) {
        mutateActive(list => {
            const i = list.findIndex(x => x.id === entry.id);
            if (i < 0) return null;
            list[i] = entry;
            return list;
        });
    }
    function heartbeat() {
        mutateActive(l => {
            const e = l.find(x => x.tabId === tabId);
            if (e && Date.now() - e.updatedAt > 25000) { e.updatedAt = Date.now(); return l; }
            return null;
        });
    }

    /* ===================================================================== * UI & CATEGORY AUDIO ALERTS (v15.3: (see CHANGELOG.txt) */
    function mk(tag, css, text) {
        const e = document.createElement(tag);
        if (css) e.style.cssText = css;
        if (text !== undefined && text !== null) e.textContent = text;
        return e;
    }
    function ui() {
        const parent = document.documentElement;
        if (!parent) return null;
        if (!uiHost || !uiHost.isConnected) {
            uiHost = document.createElement('div');
            uiHost.style.cssText = 'all:initial;';
            uiRoot = uiHost.attachShadow({ mode: 'closed' });
            parent.appendChild(uiHost);
            overlayEl = null; banner = null;
        }
        return uiRoot;
    }

    /* ---- audio unlock: Chrome blocks sound until the user clicks/presses a key once ---- */
    let audioUnlocked = false;
    function unlockAudio() {
        if (audioUnlocked) return;
        try {
            const AC = window.AudioContext || window.webkitAudioContext;
            if (!AC) return;
            audioCtx = audioCtx || new AC();
            audioCtx.resume().then(() => { audioUnlocked = (audioCtx.state === 'running'); }).catch(() => {});
            const b = audioCtx.createBuffer(1, 1, 22050);
            const s = audioCtx.createBufferSource();
            s.buffer = b;
            s.connect(audioCtx.destination);
            s.start(0);
        } catch (e) {}
    }
    ['pointerdown', 'mousedown', 'keydown', 'touchstart', 'click'].forEach(ev => {
        try { window.addEventListener(ev, unlockAudio, { capture: true, passive: true }); } catch (e) {}
    });

    /* ---- 5-second alert sound, then stops by itself ---- */
    let alertTimer = null, alertOscs = [], alertMaster = null;

    function stopAlertSound() {
        clearTimeout(alertTimer);
        alertTimer = null;
        try {
            if (alertMaster && audioCtx) {
                alertMaster.gain.cancelScheduledValues(0);
                alertMaster.gain.setValueAtTime(0, audioCtx.currentTime);
            }
            alertOscs.forEach(o => { try { o.stop(); } catch (e) {} });
        } catch (e) {}
        alertOscs = [];
        alertMaster = null;
    }

    /* kind: 'positive' = uplifting chime (new / completed), 'negative' = warning alert (block / warning) */
    function playCategorySound(kind) {
        try {
            const AC = window.AudioContext || window.webkitAudioContext;
            if (!AC) return;
            audioCtx = audioCtx || new AC();

            const run = () => {
                stopAlertSound();
                const t0 = audioCtx.currentTime;
                const secs = ALERT_MS / 1000;
                const master = audioCtx.createGain();
                master.gain.setValueAtTime(1, t0);
                master.gain.setValueAtTime(1, t0 + secs - 0.25);
                master.gain.linearRampToValueAtTime(0, t0 + secs);   // fade-out at 5s
                master.connect(audioCtx.destination);
                alertMaster = master;

                const tone = (f, start, dur, type, vol) => {
                    const osc = audioCtx.createOscillator();
                    const g = audioCtx.createGain();
                    osc.type = type;
                    osc.frequency.setValueAtTime(f, t0 + start);
                    g.gain.setValueAtTime(0.001, t0 + start);
                    g.gain.exponentialRampToValueAtTime(vol, t0 + start + 0.02);
                    g.gain.exponentialRampToValueAtTime(0.001, t0 + start + dur);
                    osc.connect(g);
                    g.connect(master);
                    osc.start(t0 + start);
                    osc.stop(t0 + start + dur + 0.02);
                    alertOscs.push(osc);
                };

                if (kind === 'positive') {
                    // ascending chime C5-E5-G5, repeated every 1 second for 5 seconds
                    for (let t = 0; t < secs - 0.6; t += 1.0) {
                        [523.25, 659.25, 783.99].forEach((f, i) => tone(f, t + i * 0.11, 0.28, 'sine', 0.2));
                    }
                } else if (kind === 'negative') {
                    // BIOHAZARD ALARM: deep rising containment-breach horn (200Hz -> 300Hz swell, once per second)
                    // + dissonant tritone layer + two sharp warning pings per cycle, for 5 seconds
                    const CYCLE = 1.0, LOWF = 200, HIGHF = 300;
                    const horn = (type, mult, vol) => {
                        const osc = audioCtx.createOscillator();
                        const g = audioCtx.createGain();
                        osc.type = type;
                        g.gain.setValueAtTime(0.0001, t0);
                        for (let c = 0; c < secs; c += CYCLE) {
                            osc.frequency.setValueAtTime(LOWF * mult, t0 + c);
                            osc.frequency.linearRampToValueAtTime(HIGHF * mult, t0 + c + 0.75);
                            g.gain.setValueAtTime(0.0001, t0 + c);
                            g.gain.linearRampToValueAtTime(vol, t0 + c + 0.12);   // fast swell
                            g.gain.setValueAtTime(vol, t0 + c + 0.6);
                            g.gain.linearRampToValueAtTime(0.0001, t0 + c + 0.95); // drop before next cycle
                        }
                        osc.connect(g);
                        g.connect(master);
                        osc.start(t0);
                        osc.stop(t0 + secs + 0.05);
                        alertOscs.push(osc);
                    };
                    horn('sawtooth', 1, 0.5);        // main deep horn
                    horn('square', 1.414, 0.14);     // tritone = uneasy, hazardous feel
                    for (let c = 0; c < secs - 0.3; c += CYCLE) {
                        tone(1500, c + 0.50, 0.07, 'square', 0.16);   // warning ping 1
                        tone(1500, c + 0.70, 0.07, 'square', 0.16);   // warning ping 2
                    }
                }
                alertTimer = setTimeout(stopAlertSound, ALERT_MS + 150);   // hard stop
            };

            if (audioCtx.state === 'suspended') audioCtx.resume().then(run).catch(() => {});
            else run();
        } catch (e) {}
    }

    function notify(title, msg, soundKind) {
        if (soundKind) playCategorySound(soundKind);
        try {
            if (typeof GM_notification === 'function') {
                // silent:false -> the OS notification sound is a backup if the page audio is blocked
                GM_notification({ title: title, text: msg, timeout: 8000, silent: false });
            }
        } catch (e) {}
    }
    /* v16.32: ONE "NEW survey" alert per survey, with stronger no-ID matching. (see CHANGELOG.txt) */
    function freshIdKeys(entry) {
        const out = [];
        ((entry && entry.keys) || []).forEach(k => {
            if (!k || typeof k !== 'string') return;
            if (k.startsWith('qo::') || k.startsWith('qq::') || k.startsWith('ao::') || k.startsWith('tp::')) return;
            if (k.startsWith('lk::') && k.includes('/*') && !(entry && entry.projectKey)) return;   // wildcard link key can collide between surveys
            out.push(k);
        });
        if (entry && entry.projectKey && !out.includes(entry.projectKey)) out.push(entry.projectKey);
        return out;
    }
    function freshSeenPrune(o) {
        const now = Date.now();
        Object.keys(o).forEach(k => {
            const ts = Number(o[k]);
            const age = now - ts;
            if (!Number.isFinite(ts) || age < 0 || age >= FRESH_SEEN_MS) delete o[k];
        });
        const ks = Object.keys(o);
        if (ks.length > MAX_KEYS * 2) ks.sort((a, b) => Number(o[a]) - Number(o[b]))
            .slice(0, ks.length - MAX_KEYS * 2).forEach(k => delete o[k]);
    }
    function freshSeenCheck(entry) {
        try {
            const st = gGet(FRESH_SEEN_KEY, null);
            if (!st || !entry) return false;
            const now = Date.now();
            const ok = (value) => {
                const ts = Number(value), age = now - ts;
                return Number.isFinite(ts) && age >= 0 && age < FRESH_SEEN_MS;
            };
            const ids = st.ids || {}, qs = st.qs || {};
            // Stable, non-wildcard survey IDs/links are strong enough on their own.
            if (freshIdKeys(entry).some(k => ok(ids[k]))) return true;

            // Without a stable ID, require several distinctive question matches
            // across multiple pages. Three generic/same-page questions must not
            // suppress a NEW alert for an unrelated survey.
            const pageHits = new Set();
            let n = 0;
            (entry.keys || []).forEach(k => {
                if (typeof k !== 'string' || !k.startsWith('qo::') || !entry.top || !entry.top[k] || !ok(qs[k])) return;
                n++;
                const page = entry.pageOf && entry.pageOf[k];
                if (page) pageHits.add(page);
            });
            return n >= MIN_MATCHES && pageHits.size >= MIN_MATCH_PAGES;
        } catch (e) { return false; }
    }
    function freshSeenMark(entry) {
        try {
            if (!entry) return;
            withLock(() => {
                const st = gGet(FRESH_SEEN_KEY, null) || {};
                const ids = st.ids || {}, qs = st.qs || {};
                const now = Date.now();
                freshIdKeys(entry).forEach(k => { ids[k] = now; });
                (entry.keys || []).forEach(k => { if (typeof k === 'string' && k.startsWith('qo::')) qs[k] = now; });
                freshSeenPrune(ids); freshSeenPrune(qs);
                gSet(FRESH_SEEN_KEY, { ids: ids, qs: qs });
            });
        } catch (e) {}
    }
    function freshSeenClear(keys) {
        try {
            withLock(() => {
                const st = gGet(FRESH_SEEN_KEY, null);
                if (!st) return;
                const ids = st.ids || {}, qs = st.qs || {};
                (keys || []).forEach(k => { delete ids[k]; delete qs[k]; });
                gSet(FRESH_SEEN_KEY, { ids: ids, qs: qs });
            });
        } catch (e) {}
    }
    function freshSignal(entry) {
        const msg = 'No duplicate found. Timer started ' + fmtDT(entry.startedAt) + '. Take at least 12 minutes.';
        notify('✅ Fresh survey', msg, 'positive');
        try { if (navigator.vibrate) navigator.vibrate(120); } catch (e) {}
        if (!GREEN_BADGE || blockActive) return;
        const root = ui();
        if (!root) return;
        const el = mk('div', 'position:fixed;top:max(10px,env(safe-area-inset-top,0px));right:10px;z-index:2147483647;background:#1e9e4a;color:#fff;padding:6px 12px;border-radius:999px;font:600 12px sans-serif;box-shadow:0 2px 8px rgba(0,0,0,.35);pointer-events:none;', '✅ New survey');
        root.appendChild(el);
        setTimeout(() => {
            try { el.remove(); } catch (e) {}
            if (!blockActive && uiHost) {
                try { uiHost.remove(); } catch (e) {}
                uiHost = null; uiRoot = null; overlayEl = null; banner = null;
            }
        }, GREEN_BADGE_MS);
    }
    function showBanner(title, msg, color, soundKind) {
        if (blockActive) return;
        if (QUIET_MODE) { notify(title, msg, soundKind); return; }
        if (soundKind) playCategorySound(soundKind);
        const root = ui();
        if (!root) return;
        if (banner && banner.isConnected) banner.remove();
        banner = mk('div', 'position:fixed;top:max(15px,env(safe-area-inset-top,0px));right:15px;z-index:2147483647;background:' + color + ';color:#fff;padding:12px 16px;border-radius:8px;font-family:sans-serif;box-shadow:0 4px 15px rgba(0,0,0,0.4);max-width:350px;font-size:13px;line-height:1.4;');
        banner.appendChild(mk('div', 'font-weight:bold;margin-bottom:4px;', title));
        banner.appendChild(mk('div', '', msg));
        root.appendChild(banner);
        clearTimeout(bannerTimer);
        bannerTimer = setTimeout(() => { if (banner) banner.remove(); }, 8000);
    }
    function playBeep() {
        playCategorySound('negative');
        try { if (navigator.vibrate) navigator.vibrate([200, 100, 200]); } catch (e) {}
    }
    function clearBlock() {
        blockActive = false;
        lastBlock = null;
        setStatus(null);
        if (overlayEl) { try { overlayEl.remove(); } catch (e) {} }
        overlayEl = null;
    }
    function renderOverlay() {
        const root = ui();
        if (!root || !lastBlock) return;
        if (overlayEl && overlayEl.isConnected) return;
        const rec = lastBlock.rec;
        overlayEl = mk('div', 'position:fixed;top:0;left:0;width:100%;height:100%;background:rgba(120,10,20,0.97);z-index:2147483647;display:flex;align-items:center;justify-content:center;font-family:sans-serif;color:#fff;text-align:center;padding:20px;box-sizing:border-box;');
        const card = mk('div', 'background:rgba(0,0,0,0.5);padding:28px;border-radius:12px;max-width:560px;width:100%;border:2px solid #ff4d4d;');
        card.appendChild(mk('h2', 'margin:0 0 10px;color:#ffeb3b;font-size:20px;line-height:1.3;', '⛔ You already completed this survey'));
        card.appendChild(mk('p', 'font-size:15px;line-height:1.5;margin:0 0 10px;', 'Same survey detected. It is blocked for ' + Math.round(lockDaysOf(rec) / DAY) + ' days after completion.'));
        if (rec) {
            card.appendChild(mk('div', 'font-size:12px;opacity:.9;margin:10px 0;word-break:break-word;',
                'Completed: ' + fmtDT(rec.ts) + '  |  Allowed again after: ' + fmtDT(rec.ts + lockDaysOf(rec))));
        }
        card.appendChild(mk('div', 'font:11px monospace;opacity:.7;margin:6px 0;word-break:break-all;',
            'Survey: ' + (lastBlock.pk || '-') + '  |  ' + (getEmpName() ? getEmpName() + '  |  ' : '') + 'ID: ' + getClientId()));
        const row = mk('div', 'display:flex;gap:10px;justify-content:center;flex-wrap:wrap;margin-top:12px;');
        const closeBtn = mk('button', 'background:#ffeb3b;color:#000;border:none;padding:12px 20px;border-radius:6px;font-weight:bold;cursor:pointer;font-size:14px;', 'Close tab');
        closeBtn.onclick = () => { try { window.close(); } catch (e) {} };
        row.appendChild(closeBtn);
        card.appendChild(row);
        overlayEl.appendChild(card);
        root.appendChild(overlayEl);
    }
    /* v16.28: REPEAT diagnostics. Saves exactly what evidence caused the repeat verdict, so a late "repeat" (after a NEW alert (see CHANGELOG.txt) */
    function recordBlockWhy(entry, verdict, projKey, linkKey, log) {
        const rec = verdict.block || {};
        const now = Date.now();
        const row = (log || []).find(r => r && r.ts === rec.ts) || null;
        const parts = [
            'direct key matches: ' + verdict.dm,
            'question matches: ' + verdict.qm,
            'option matches: ' + verdict.ao,
            'survey key: ' + (projKey || linkKey || '-'),
            'matched record: completed ' + (rec.ts ? fmtDT(rec.ts) + ' (' + Math.round((now - rec.ts) / 60000) + ' min ago)' : '?'),
            row ? 'record source: ' + (row.source || '-') + ', took ' + fmtDur(row.durMs) + ', domain ' + (row.domain || '-') : 'record source: (not in log)',
            entry ? 'this session: started ' + fmtDT(entry.startedAt) + ', questions ' + qCountOf(entry) + ', fresh-alert-given ' + !!entry.fresh : 'no session'
        ];
        if (rec.ts && now - rec.ts < 30 * MIN) parts.push('!! the matched record was made only ' + Math.round((now - rec.ts) / 60000) + ' min ago: probably a PREMATURE completion in this same survey');
        const txt = parts.join('\n   ');
        if (scanDbg.blk !== txt) { scanDbg.blk = txt; gSet('argon_v16_lastblock', { ts: now, txt: txt, href: location.href }); }
    }
    function enforceBlock(rec, pk) {
        if (blockActive) return;
        blockActive = true;
        setStatus('repeat', null, rec);
        lastBlock = { rec: rec, pk: pk || '', href: location.href };
        if (banner && banner.isConnected) banner.remove();
        notify('⛔ Duplicate survey blocked', 'You already completed this survey. Locked until ' + fmtDT(rec.ts + lockDaysOf(rec)));
        playBeep();
        renderOverlay();
    }
    function overrideActive(projKey) {
        const ov = tabGet('ov');
        if (!ov || typeof ov !== 'object') return false;
        if (ov.pk && projKey) return ov.pk === projKey;
        return ov.host === host && Date.now() - ov.ts < IDLE_MS;
    }

    /* =====================================================================
     * EVALUATION
     * ===================================================================== */
    function evaluate(entry, projKey, linkKey, locks, log, extraKeys) {
        const out = { block: null, matches: 0, dm: 0, qm: 0, ao: 0 };
        let topicHits = 0, topicRec = null;
        const now = Date.now();
        /* v16.41: topic keys that show up in 3+ different finished surveys of a topic-host are generic (shared words) -> ignored */
        const tpFreq = {}, tpGroups = {};
        if (IS_DIG) {
            (log || []).forEach(r => {
                if (!r || (r.status || 'Completed') !== 'Completed' || !Array.isArray(r.altKeys)) return;
                new Set(r.altKeys).forEach(k => { if (String(k).startsWith('tp::')) tpFreq[k] = (tpFreq[k] || 0) + 1; });
            });
        }
        const isGenericTp = (k) => !isCatTp(k) && !hostIs('bavsurveys.com') && (tpFreq[k] || 0) >= 3;   // v16.74: a category key never becomes generic
        const direct = IS_DIG ? [] : [projKey, linkKey].concat(extraKeys || []).filter(Boolean);   // v16.42: topic hosts - link/id never decides
        /* v15.8: a wildcard link key (lk::host/a/x/b) can collide between two different surveys on the same host. (see CHANGELOG.txt) */
        const isWildLk = (k) => k.startsWith('lk::') && k.includes('/*');
        let wildLkOnly = false;

        const myIds = [projKey, linkKey].filter(Boolean);
        const ulist = myIds.length ? adminUnlockList().filter(u => myIds.includes(u.pk) && (!u.id || u.id === getClientId())) : [];
        const remoteUnlocked = (ts) => ulist.some(u => Number(ts) <= u.ts);
        const foreign = (k, pk0) => !!(projKey && pk0 && k.startsWith('id::') && normKey(pk0) !== projKey);
        const legacyForeign = (k, r) => {
            if (!projKey || !r || r.pk || !k.startsWith('id::')) return false;
            const row = log.find(x => x && x.ts === r.ts && x.link);
            const truth = row ? (projectKeyFromHref(row.link) || '') : '';
            if (truth) return truth !== k;
            const same = Object.keys(locks).filter(x => x.startsWith('id::') && locks[x] && locks[x].ts === r.ts && !locks[x].pk);
            return same.length >= 2;
        };
        direct.forEach(k => {
            const r = locks[k];
            if (r && lockValid(r)) {
                if (remoteUnlocked(r.ts)) return;
                if (foreign(k, r.pk) || legacyForeign(k, r)) return;
                if (k.startsWith('tp::')) { out.matches++; return; }   // v16.6: topic key corroborates, never blocks alone
                if (isWildLk(k)) { out.matches++; wildLkOnly = !out.block; return; }
                if (!out.block) out.block = r;
                wildLkOnly = false;
                out.matches++;
            }
        });

        if (!out.block && direct.length) {
            const hit = log.find(r => {
                if (!r || r.unlocked || (r.status || 'Completed') !== 'Completed' || now - r.ts >= (Number(r.ld) >= 1 && Number(r.ld) <= 30 ? r.ld * DAY : LOCK_MS) || remoteUnlocked(r.ts)) return false;
                const rl = r.linkKey || linkKeyFromUrl(r.link || '');
                const rpk = normKey(r.projectKey || '');
                /* v16.12 FIX: filter out null/empty values BEFORE calling startsWith (this was the "Cannot read properties of null" crash) */
                const pool = [rpk, rl].concat((r.altKeys || []).map(normKey)).filter(Boolean).filter(k => !k.startsWith('tp::'));
                const rowTruth = (projKey && !rpk) ? (projectKeyFromHref(r.link || '') || '') : '';
                return direct.some(k => pool.includes(k) && !foreign(k, rpk) && !(rowTruth && k.startsWith('id::') && rowTruth !== k) && (!isWildLk(k) || !!projKey));
            });
            if (hit) { out.block = { s: 'completed', ts: hit.ts, d: hit.ld }; out.matches++; wildLkOnly = false; }   // v16.5: keep the row's per-record lock days so the block screen shows the right number
        }

        if (entry) {
            entry.keys.forEach(k => {
                if (k.startsWith('qo::') || k.startsWith('qq::') || k.startsWith('ao::')) return;
                if (IS_DIG && (k.startsWith('id::') || k.startsWith('lk::'))) return;   // v16.42
                const r = locks[k];
                if (r && lockValid(r)) {
                    if (remoteUnlocked(r.ts)) return;
                    if (foreign(k, r.pk) || legacyForeign(k, r)) return;
                    if (k.startsWith('tp::')) {
                        if (!r.h || r.h === entry.host) {
                            if (IS_DIG) {
                                if (isGenericTp(k)) return;
                                const g = tpGroups[r.ts] || (tpGroups[r.ts] = { n: 0, rec: r });   // group hits per saved survey
                                g.n++;
                                if (isCatTp(k)) g.cat = true;   // v16.74: same product category as this saved survey
                            } else { topicHits++; if (!topicRec) topicRec = r; }
                        }
                        out.matches++;
                        return;
                    }
                    if (isWildLk(k)) { out.matches++; if (!out.block) wildLkOnly = true; return; }
                    if (!out.block) out.block = r;
                    wildLkOnly = false;
                    out.matches++;
                }
            });

            /* v16.41: topic-host (Upside / ShopperMX): the topic must match ONE saved survey well, not just share a word. (see CHANGELOG.txt) */
            if (IS_DIG) {
                let best = null;
                Object.keys(tpGroups).forEach(t => { const g = tpGroups[t]; if (!best || g.n > best.n) best = g; });
                if (best) {
                    const myTp = entry.keys.filter(k => k.startsWith('tp::') && !isGenericTp(k)).length;
                    const saved = Object.keys(locks).filter(k => k.startsWith('tp::') && locks[k] && locks[k].ts === best.rec.ts && !isGenericTp(k)).length;
                    const denom = Math.max(1, Math.min(saved || best.n, myTp || best.n));
                    if (denom <= 1 || (best.n >= 2 && best.n / denom >= 0.6)) { topicHits = best.n; topicRec = best.rec; }
                }
                /* v16.74: same product CATEGORY (chocolate / biscuits / beer ...) as a saved survey on this host = same topic, whatever the brand */
                const catGroup = Object.keys(tpGroups).map(t => tpGroups[t]).find(g => g.cat);
                if (catGroup) { topicHits = Math.max(topicHits, 2); if (!topicRec) topicRec = catGroup.rec; }
                /* v17.07: surveys saved BEFORE the category keys existed (old topic text only) - same category as THIS survey = repeat */
                try {
                    const myCats = new Set(entry.keys.map(catNameOfTp).filter(Boolean));
                    if (myCats.size) {
                        const eh = entry.firstHost || entry.host;
                        (log || []).some(r => {
                            if (!r || r.unlocked || (r.status || "Completed") !== "Completed" || !r.topic) return false;
                            if (now - r.ts >= (Number(r.ld) >= 1 && Number(r.ld) <= 30 ? r.ld * DAY : LOCK_MS) || remoteUnlocked(r.ts)) return false;
                            if (r.domain && r.domain !== eh && r.domain !== entry.host) return false;
                            const rc = topicCategoryOf(r.topic);
                            if (!rc || !myCats.has(rc.name)) return false;
                            topicHits = Math.max(topicHits, 2);
                            if (!topicRec) topicRec = { s: "completed", ts: r.ts, d: r.ld };
                            return true;
                        });
                    }
                } catch (e) {}
            }
            /* v17.08: same-topic hosts (every survey there is the same one): a completed survey on this host that is still locked = REPEAT. Works on every host, not only topic hosts. */
            try {
                const stList = sameTopicHosts();
                const myHosts = [entry.host, entry.firstHost].map(noWww).filter(h => h && stList.includes(h));
                if (!out.block && myHosts.length) {
                    const rr = (log || []).find(r => r && !r.unlocked && (r.status || 'Completed') === 'Completed' && myHosts.includes(noWww(r.domain)) &&
                        now - r.ts < (Number(r.ld) >= 1 && Number(r.ld) <= 30 ? r.ld * DAY : LOCK_MS) && !remoteUnlocked(r.ts));
                    if (rr) { out.block = { s: 'completed', ts: rr.ts, d: rr.ld }; out.topicFirst = true; }
                }
            } catch (e) {}
            /* v16.40 TOPIC FIRST: compare the saved main topic first (fast). (see CHANGELOG.txt) */
            const linkSame = direct.some(k => locks[k] && lockValid(locks[k]) && !remoteUnlocked(locks[k].ts));
            if (!out.block && topicHits >= 1 && (linkSame || topicHits >= 2) && topicRec) {
                out.block = topicRec; out.topicFirst = true;
            }
            out.dm = out.matches;
            const comp = [];
            const qmap = entry.qq || {};
            const topM = entry.top || {}, ancM = entry.anc || {};
            const myPk = IS_DIG ? '' : (entry.projectKey || projKey || '');   // v16.42
            entry.keys.forEach(k => {
                if (!k.startsWith('qo::')) return;
                let r = locks[k], fuzzy = false;
                if (!lockValid(r)) { const k2 = qmap[k]; r = k2 ? locks[k2] : null; fuzzy = true; }
                if (!lockValid(r) || remoteUnlocked(r.ts)) return;
                let weak = false;
                if (myPk) {
                    const rpk = normKey(r.pk || '');
                    /* v16.38: same survey TOPIC but a NEW link/project id (e.g. (see CHANGELOG.txt) */
                    if (rpk && rpk !== myPk && !(topicHits >= 1 && (!r.h || r.h === entry.host))) return;
                    if (!rpk && fuzzy) return;
                    if (!rpk) weak = true;
                } else if (r.h && r.h !== entry.host) return;
                comp.push({ k: k, r: r, weak: weak, fuzzy: fuzzy });
            });
            const strong = comp.filter(c => !c.weak), weakL = comp.filter(c => c.weak);
            const pgs = (arr) => new Set(arr.map(c => entry.pageOf[c.k]).filter(Boolean));
            let okStrong;
            if (myPk) {
                const minM = IS_UT ? 2 : MIN_MATCHES;
                okStrong = strong.length >= SINGLE_PAGE_MATCHES || (strong.length >= minM && pgs(strong).size >= MIN_MATCH_PAGES);
            } else {
                const nTop = strong.filter(c => topM[c.k]).length;
                const topOk = IS_UT || nTop >= 1;
                const minS = IS_UT ? 2 : NOID_MIN_STRONG;
                const strongPages = pgs(strong).size;
                okStrong =
                    (topOk && (strong.length >= NOID_SINGLE_PAGE || (strong.length >= minS && strongPages >= MIN_MATCH_PAGES))) ||
                    (strong.length >= NOID_NO_TOPIC_MATCHES && strongPages >= MIN_MATCH_PAGES);
            }
            const okWeak = weakL.length >= 8 && pgs(weakL).size >= 3;

            let aoHits = 0;
            entry.keys.forEach(k => {
                if (!k.startsWith('ao::')) return;
                const r = locks[k];
                if (!lockValid(r) || remoteUnlocked(r.ts)) return;
                if (myPk) {
                    if (normKey(r.pk || '') !== myPk) return;
                } else if (!r.h || r.h !== entry.host) return;
                aoHits++;
            });
            const okCombo = strong.length >= 1 && aoHits >= OPTION_COMBO_MIN_HITS &&
                (!!myPk || IS_UT || strong.some(c => topM[c.k]));

            const okTopic = (topicHits >= 1 && (strong.length >= 2 || (strong.length >= 1 && aoHits >= 1) || aoHits >= 2)) ||
                            (IS_DIG && topicHits >= 2);   // v16.39: Upside - 2+ matching topic keys alone is enough to block
            if (!out.block && (okStrong || okWeak || okCombo || okTopic)) {
                out.block = (okStrong || okCombo) ? strong[0].r
                          : okTopic ? (strong[0] ? strong[0].r : topicRec)
                          : weakL[0].r;
            }
            /* v15.8: if the ONLY block evidence was a wildcard link key and no question/option match confirms it, do not block (likely (see CHANGELOG.txt) */
            if (wildLkOnly && !okStrong && !okWeak && !okCombo && !okTopic) out.block = null;
            /* v16.42: on Upside / ShopperMX the same questions repeat across DIFFERENT surveys, so a block needs the TOPIC to match (o (see CHANGELOG.txt) */
            if (IS_DIG && out.block && !topicHits && !(strong.length >= 8 && pgs(strong).size >= MIN_MATCH_PAGES)) out.block = null;
            out.qm = comp.length;
            out.ao = aoHits;
            out.matches += comp.length + aoHits;
        }
        return out;
    }


    /* =====================================================================
     * MAIN SCAN
     * ===================================================================== */
    function utPending() {
        const lq = tabGet('lastq');
        return !!(lq && Date.now() - lq.ts < 60 * MIN);
    }

    /* v16.9: scan diagnostics. Every early exit of the scan records WHY, and any exception is
       shown in the menu instead of being swallowed silently. */
    let scanDbg = { ts: 0, why: 'not run yet', err: '', ctrls: -1, fps: -1, pk: '', runs: 0 };
    function runScan() {
        scanDbg.runs++; scanDbg.ts = Date.now(); scanDbg.err = '';
        if (statusKind === 'error') setStatus(null);
        try { runScanInner(); }
        catch (e) {
            scanDbg.why = 'ERROR';
            scanDbg.err = String((e && e.stack) || e).replace(/\s+/g, ' ').slice(0, 320);
            setStatus('error');
        }
    }
    /* v16.25 USERTESTING SCREEN-OUT ("Unfortunately, ..."): (see CHANGELOG.txt) */
    /* v16.44 UserTesting: after the screener answer the NEXT page often says "you qualify / start the test". (see CHANGELOG.txt) */
    /* v16.48: UserTesting is marked COMPLETED only by Lootwalls status=completed. (see CHANGELOG.txt) */
    const UT_GUESS_COMPLETE = false;
    const UT_QUALIFY_RE = /you(?:\s+have|'ve|\u2019ve)?\s+qualif|you(?:\s+are|'re|\u2019re)\s+(?:eligible|qualified|selected|a match|a good match)|you(?:\s+have|'ve|\u2019ve)\s+been\s+(?:selected|chosen)|(?:start|begin|continue to|proceed to|ready to (?:start|begin))\s+(?:the\s+|your\s+)?(?:test|study|session|task|survey|next)|next (?:step|part)|you(?:'ll|\u2019ll| will)\s+(?:now|be asked|need to|record)|great news|good news/i;
    function utQualifyPage() {
        try {
            const t = (document.body.innerText || '').slice(0, 5000);
            if (UT_QUALIFY_RE.test(t)) return true;
            const btns = document.querySelectorAll('button, [role="button"], a[class*="btn"], a[class*="button"], input[type="submit"]');
            for (let i = 0; i < btns.length && i < 40; i++) {
                const b = btns[i];
                if (!isVisible(b)) continue;
                const bt = clean(b.innerText || b.value || '').toLowerCase();
                if (/^(?:start|begin|continue|next|proceed|get started|let(?:'|\u2019)?s go|go to (?:the )?(?:test|study)|take the test)\b/.test(bt)) return true;
            }
        } catch (e) {}
        return false;
    }
    const UT_DQ_RE = /unfortunately|not (?:a )?(?:good )?match|(?:doesn|does)(?:'|\u2019)?t match|do(?:es)? not match|(?:didn|did|don|do)(?:'|\u2019)?t qualify|(?:did|do) not qualify|not qualified|not eligible|no longer (?:available|accepting|open)|(?:study|test|session|survey) (?:is )?(?:now )?(?:full|closed)|quota|screened out|not a fit|isn(?:'|\u2019)?t a fit|unable to (?:continue|proceed)|have not been selected|weren(?:'|\u2019)?t selected|were not selected/i;
    function utScreenOutCheck() {
        if (!document.body) return false;
        /* v16.25b: works on ANY survey site: if a survey was just locked (last 3 min) and now a screen-out page shows ("Unfortunat (see CHANGELOG.txt) */
        const lf0 = gGet(LASTFINAL_KEY, null);
        const recentFinal = !!(lf0 && !lf0.undone && !lf0.lootHref && Date.now() - lf0.ts < 3 * MIN);
        if (!IS_UT && !recentFinal) return false;
        let t = '';
        try { t = clean(document.body.innerText || '').toLowerCase().slice(0, 3000); } catch (e) { return false; }
        if (!UT_DQ_RE.test(t)) return false;
        let hasQ = false;
        try { hasQ = visibleControls([document]).length > 0; } catch (e) {}
        if (hasQ) return false;                         // a normal question page that merely contains the word
        const mine = loadActive().find(e => e.tabId === tabId);
        if (mine) removeEntry(mine);
        resetAttemptTimer();   // v16.77
        tabSet('lastq', undefined); tabSet('utgone', undefined); tabSet('term', undefined);
        const lf = gGet(LASTFINAL_KEY, null);
        if (lf && !lf.undone && !lf.lootHref && Date.now() - lf.ts < 10 * MIN) {
            const row = loadLog().find(r => r.id === lf.id);
            if (row && /Survey end/i.test(row.source || '')) {
                removeCompletedLocks(lf.keys, lf.ts);
                mutateLog(a => {
                    const x = a.find(r => r.id === lf.id);
                    if (x) { x.status = 'Disqualified (screen-out after submit)'; x.source = 'Corrected: screen-out'; }
                });
                lf.undone = true;
                gSet(LASTFINAL_KEY, lf);
                registerMenu(true);
            }
        }
        return true;
    }

    function runScanInner() {
        if (!gateOpen) { scanDbg.why = 'access gate closed (Pending/Blocked)'; return; }
        if (adminBlocked) { scanDbg.why = 'admin block screen is active'; return; }
        lastRun = Date.now();
        if (!document.body) { scanDbg.why = 'no document.body yet'; return; }

        if (blockActive) {
            if (lastBlock && lastBlock.href !== location.href) clearBlock();
            else { scanDbg.why = 'repeat-block screen is active'; return; }
        }

        const href = location.href;
        if (href !== lastHref) { lastHref = href; pageEnterTime = Date.now(); }
        /* v16.56: a portal /dashboard page is never a survey (no block, no topic, no keys), BUT a survey that is running in this t (see CHANGELOG.txt) */
        const dashEnd = pathExcluded() && /\/dashboard(?:[\/?#]|$)/i.test(location.pathname) && !!loadActive().find(e => e.tabId === tabId);
        if (pathExcluded() && !dashEnd) { scanDbg.why = 'URL path is excluded (login/settings/entry/router…)'; return; }

        noteSeen();
        const projKey = extractProjectKey();
        const linkKey = isRouterDomain ? null : linkKeyFromUrl(href);

        { try { if (utScreenOutCheck()) { scanDbg.why = 'screen-out page: no lock'; setStatus(null); return; } } catch (e) { dbg('ut dq error', e); } }

        const dn = tabGet('done');
        if (dn && Date.now() - dn.ts < DONE_MS && (dn.href === href || (projKey && dn.projectKey === projKey) || (linkKey && dn.linkKey === linkKey))) { scanDbg.why = 'paused 5 min: a survey was just completed in this tab (done-guard)'; setStatus(null); return; }

        const roots = collectRoots();
        observeRoots(roots);
        const ctrls = visibleControls(roots);
        const psig = pageSignature(roots, ctrls);
        const now = Date.now();

        const mine = loadActive().find(e => e.tabId === tabId) || null;
        let deep = deepWanted(mine);
        let fps = scanQuestions(roots, ctrls, deep);
        if (fps.length && mine) { try { const es1 = gGet(ENDSEEN_KEY, null); if (es1 && es1.id === mine.id) gSet(ENDSEEN_KEY, null); } catch (e) {} }   // v16.57: another question page -> that was not the end
        let ik = isRouterDomain ? [] : Array.from(new Set(iframeKeys().concat(deep ? deepPageKeys() : [])));
        scanDbg.ctrls = ctrls.length; scanDbg.fps = fps.length; scanDbg.pk = projKey || linkKey || '';

        let utDone = false;
        /* v16.35: UserTesting pre-study steps (?step=screener / legal / consent ...) are NOT the survey end: (see CHANGELOG.txt) */
        const utPre = IS_UT && /[?&]step=(?:screener|legal|consent|nda|terms|welcome|intro|device|setup)\b/i.test(href);
        if (utPre) { tabSet('lastq', undefined); tabSet('utgone', undefined); }
        if (UT_GUESS_COMPLETE && IS_UT && !utPre && mine && qCountAll(mine) >= MIN_QUESTIONS_FOR_FINAL) {
            let isLast = false, still = false;
            try {
                const txt = (document.body.innerText || '').slice(0, 5000);
                const re = /\b(\d{1,3})\s*(?:of|\/)\s*(\d{1,3})\b/gi;
                let pm;
                while ((pm = re.exec(txt))) {
                    still = true;
                    if (pm[1] === pm[2] && Number(pm[2]) >= 3) { isLast = true; break; }
                }
            } catch (e) {}
            if (!isLast && utQualifyPage()) {
                tabSet('lastq', undefined); tabSet('utgone', undefined);   // v16.44: qualify / start page -> the study continues, not finished
            } else if (isLast) {
                tabSet('lastq', { id: mine.id, ts: now, fp: fps.length ? fps[0].fp : '' });
                tabSet('utgone', undefined);
            } else {
                const lq = tabGet('lastq');
                if (lq && lq.id === mine.id && now - lq.ts < 60 * MIN) {
                    const sameQ = !!(fps.length && lq.fp && fps[0].fp === lq.fp);
                    if (still || sameQ) tabSet('utgone', undefined);
                    else {
                        const g = tabGet('utgone');
                        if (!g || g.id !== mine.id) tabSet('utgone', { id: mine.id, ts: now });
                        else if (now - g.ts > 3000) utDone = true;
                    }
                }
            }
        }

        if (mine && !(IS_UT && utQualifyPage()) && (utDone || (!fps.length && qCountAll(mine) >= 1 && now - mine.startedAt > 8000))) {
            let termRaw = utDone ? 'completed' : detectTerminal(ctrls);
            /* v16.77: a DISQUALIFY page is recognised after any number of questions (even 1-2), 'completed' still needs 3+ questions and 45s */
            if (termRaw === 'completed' && !utDone && (qCountAll(mine) < MIN_QUESTIONS_FOR_FINAL || now - mine.startedAt <= 45000)) termRaw = null;
            if (IS_UT && !UT_GUESS_COMPLETE && termRaw === 'completed') termRaw = null;   // v16.48: UserTesting completes via Lootwalls only
            /* v15.8: require the same terminal verdict on the same URL in two consecutive scans, so a loading state or question text t (see CHANGELOG.txt) */
            let term = null;
            if (termRaw) {
                const prev = tabGet('term');
                if (prev && prev.kind === termRaw && prev.href === href && now - prev.ts >= 1000) term = termRaw;
                else { tabSet('term', { kind: termRaw, href: href, ts: now }); scheduleScan(1500); }
            } else {
                tabSet('term', undefined);
            }
            if (term === 'completed' && IS_UT && isUtPreStepUrl(href)) { tabSet('term', undefined); return; }   // v16.37: screener/legal step is never an end page
            if (term === 'completed') {
                tabSet('term', undefined);
                /* v16.57: do NOT add to the sheet / lock here. Remember the end screen; Lootwalls status=completed decides. */
                const es0 = gGet(ENDSEEN_KEY, null);
                const first = !es0 || es0.id !== mine.id;
                gSet(ENDSEEN_KEY, { id: mine.id, ts: now, href: href });   // ts = last time the end screen was visible
                if (first) showBanner('\u23F3 Survey end seen', 'Waiting for Lootwalls "completed" (within 3 min). Nothing is saved until then.', '#0d6efd', null);
                setStatus(null);
                return;
            }
            if (term === 'dq') {
                try { gSet('argon_lastsurvey_v1', null); } catch (e) {}   // v16.97
                removeEntry(mine);
                resetAttemptTimer();   // v16.77
                tabSet('lastq', undefined); tabSet('utgone', undefined);
                try { gSet(ENDSEEN_KEY, null); } catch (e) {}
                setStatus(null);
                return;
            }
        }

        if (dashEnd) { scanDbg.why = 'portal dashboard: only the survey-completed check runs here'; return; }   // v16.56
        if (!projKey && !fps.length && !ik.length) { scanDbg.why = 'no survey ID and no question found on this page'; if (!mine) { saveLinkOnlySnapshot(); setStatus(null); } return; }

        let entry = touchEntry(projKey, linkKey, fps, ik, psig, !ctrls.length) || mine;
        /* v16.96: keep a SNAPSHOT of the survey session (link, keys, topic, start time) in separate storage, so Lootwalls completed can lock + log the right survey even if the live session is gone */
        try {
            if (!isLootLink(location.href)) {
                const pl = gGet('argon_lastsurvey_v1', null), n2 = Date.now();
                if (entry) {
                    if (!pl || !pl.snap || pl.tabId !== tabId || pl.id !== entry.id || n2 - pl.ts > 5000 || pl.nk !== (entry.keys || []).length) {
                        gSet('argon_lastsurvey_v1', { tabId: tabId, id: entry.id, ts: n2, nk: (entry.keys || []).length, link: entry.link || location.href, host: entry.firstHost || entry.host || host, startedAt: entry.startedAt,
                            snap: { id: entry.id, tabId: entry.tabId, host: entry.host, firstHost: entry.firstHost, link: entry.link, startedAt: entry.startedAt, updatedAt: n2, projectKey: entry.projectKey || '', keys: (entry.keys || []).slice(0, 400), pageOf: entry.pageOf || {}, qq: entry.qq || {}, top: entry.top || {}, anc: entry.anc || {}, topicTxt: entry.topicTxt || '', past1: entry.past1, fresh: !!entry.fresh } });
                    }
                } else if (!pl || pl.tabId !== tabId) {
                    gSet('argon_lastsurvey_v1', { tabId: tabId, id: '', ts: n2, nk: 0, link: location.href, host: host, startedAt: n2 });
                }
            }
        } catch (e) {}
        if (!deep && deepWanted(entry)) {
            deep = true;
            fps = scanQuestions(roots, ctrls, true);
            ik = Array.from(new Set(ik.concat(deepPageKeys())));
            entry = touchEntry(projKey, linkKey, fps, ik, psig, !ctrls.length) || entry;
        }

        const locks = loadLocks();
        const log = loadLog();
        const verdict = evaluate(entry, projKey, linkKey, locks, log, ik);
        if (verdict.block) { try { recordBlockWhy(entry, verdict, projKey, linkKey, log); } catch (e) {} }   // v16.28: remember WHY a repeat was decided

        const onFirstPage = !!(SKIP_FIRST_PAGE && entry && entry.past1 === false);

        if (verdict.block && !overrideActive(projKey)) {
            if (onFirstPage && !verdict.topicFirst) {
                setStatus('page1', entry);
                return;
            }
            const hasQuestion = verdict.topicFirst || fps.length > 0 || (entry && (qCountAll(entry) > 0 || entry.past1 === true));
            if (hasQuestion) {
                /* v16.0/v16.2: end-page safety — a page with NO answerable controls is usually an end/thank-you/interstitial page. (see CHANGELOG.txt) */
                if (ctrls.length && tabGet('noctrl')) tabSet('noctrl', undefined);   // v16.3: only touch tab storage when the flag actually exists
                if (!ctrls.length) {
                    if (detectTerminal(ctrls)) { setStatus('repeat', entry, verdict.block); return; }
                    const prevNc = tabGet('noctrl');
                    if (prevNc && prevNc.href === href && now - prevNc.ts >= 1500) {
                        tabSet('noctrl', undefined);
                        enforceBlock(verdict.block, projKey);
                        return;
                    }
                    tabSet('noctrl', { href: href, ts: now });
                    scheduleScan(1600);   // v16.3: a static page fires no MutationObserver, so force the confirming second scan
                    setStatus('checking', entry);
                    return;
                }
                enforceBlock(verdict.block, projKey);
                return;
            }
            setStatus('checking', entry);
            return;
        }

        if (onFirstPage) setStatus('page1', entry);
        else if (verdict.block) setStatus('repeat', entry, verdict.block);
        else if (freshReady(entry)) setStatus('fresh', entry);
        else setStatus('checking', entry);

        scanDbg.why = 'scan finished: ' + (statusKind || 'no status') + (onFirstPage ? ' (page 1)' : '');
        if (entry && !entry.fresh && !verdict.matches && !verdict.block && !onFirstPage &&
            freshReady(entry) && now - pageEnterTime < INITIAL_PAGE_GRACE_MS) scheduleScan(INITIAL_PAGE_GRACE_MS - (now - pageEnterTime) + 400);   // v16.9: static page fires no mutation, so re-check after the grace time
        if (entry && !entry.fresh && !verdict.matches && !verdict.block && !onFirstPage &&
            freshReady(entry) && now - pageEnterTime >= INITIAL_PAGE_GRACE_MS) {
            entry.fresh = true;
            saveEntryFlags(entry);
            /* v16.27: alert only if this survey has NOT already alerted before (until it is completed) */
            const alreadyAlerted = freshSeenCheck(entry);
            freshSeenMark(entry);
            if (!alreadyAlerted) freshSignal(entry);
            else dbg('NEW alert skipped: same survey already alerted');
        }
    }

    function scheduleScan(delay) {
        if (scanTimer) return;
        const wait = Math.max(delay || SCAN_DEBOUNCE_MS, MIN_SCAN_INTERVAL_MS - (Date.now() - lastRun), 0);
        /* v15.8: safety fallback — if requestIdleCallback never fires (frozen / bfcached tab), a plain timeout guarantees the scan (see CHANGELOG.txt) */
        scanTimer = setTimeout(() => {
            scanTimer = 1;
            let ran = false;
            const run = () => {
                if (ran) return;
                ran = true;
                scanTimer = null;
                try { runScan(); } catch (e) { dbg('scan error', e); }
            };
            if (typeof window.requestIdleCallback === 'function') {
                window.requestIdleCallback(run, { timeout: 2500 });
                setTimeout(run, 3000);
            } else {
                setTimeout(run, 0);
            }
        }, wait);
    }
    function cheapSignature() {
        if (!document.body) return '';
        return location.href + '|' + document.title + '|' + document.body.childElementCount + '|' +
            document.querySelectorAll('input,select,textarea,[role="radio"],[role="checkbox"]').length + '|' +
            document.querySelectorAll('iframe').length;
    }
    function pollTick() {
        if (!gateOpen) return;
        if (adminBlocked) return;
        if (document.hidden) return;
        tick++;
        if (blockActive && lastBlock) {
            if (location.href !== lastBlock.href) { clearBlock(); scheduleScan(200); return; }
            if (!uiHost || !uiHost.isConnected) renderOverlay();
        }
        if (location.href !== lastHref) { scheduleScan(200); return; }
        const sig = cheapSignature();
        if (sig !== lastCheapSig) { lastCheapSig = sig; scheduleScan(); }
        if (IS_UT && tick % 2 === 0 && utPending()) scheduleScan();
                if (tick % 24 === 0 && (statusKind === 'fresh' || statusKind === 'checking' || statusKind === 'page1')) {
            const e = loadActive().find(x => x.tabId === tabId);
            if (e) setStatus(statusKind, e);
        }
        if (tick % 12 === 0) { heartbeat(); syncLockDays(); registerMenu(false); }
    }
    function isOwnMutation(m) {
        const nodes = Array.prototype.slice.call(m.addedNodes).concat(Array.prototype.slice.call(m.removedNodes));
        return nodes.length > 0 && nodes.every(n => n === uiHost || n === adminHostEl || n === licHostEl);
    }
    function observeRoots(roots) {
        for (const root of roots) {
            if (observedRoots.has(root)) continue;
            try {
                const mo = new MutationObserver(muts => {
                    if (muts.every(isOwnMutation)) return;
                    scheduleScan();
                });
                mo.observe(root, {
                    childList: true, subtree: true, characterData: true, attributes: true,
                    attributeFilter: ['hidden', 'aria-hidden', 'class', 'disabled', 'role', 'aria-label', 'data-question', 'src']
                });
                observedRoots.add(root);
            } catch (e) {}
        }
    }

    /* =====================================================================
     * MENU
     * ===================================================================== */
    function setStatus(kind, entry, rec) {
        let label = '';
        const m = entry ? Math.max(0, Math.floor((Date.now() - entry.startedAt) / MIN)) : 0;
        if (kind === 'page1') label = '⏭️ Page 1 skipped • ' + m + 'm • check starts at page 2';
        else if (kind === 'checking') label = (entry && entry.past1 === true && !entry.fresh) ? '🔎 Page 2+ • ' + m + 'm • deep checking…' : '⏳ Survey detected • ' + m + 'm • checking…';
        else if (kind === 'fresh') label = '🟢 NEW survey • ' + m + 'm / ' + Math.round(FAST_MS / MIN) + 'm';
        else if (kind === 'error') label = '⚠️ Argon scan ERROR (click to see)';
        else if (kind === 'repeat') label = '🔴 REPEAT survey (done ' + (rec ? fmtDate(rec.ts) : '?') + ')';
        statusKind = kind || null;
        if (label === statusLabel) return;
        statusLabel = label;
        registerMenu(true);
    }

    function scanDebug() {
        const mine = loadActive().find(e => e.tabId === tabId) || null;
        const dn = tabGet('done');
        const L = [];
        L.push('Script v' + scriptVersion() + '  |  Access: ' + licenseStatus());
        L.push('Host: ' + host + (isRouterDomain ? '  (ROUTER domain: not scanned)' : ''));
        try { const _r = adminRules(), _h = matchAdminAny(); L.push('Gate open: ' + gateOpen + '  |  Admin rules: ' + _r.domains.length + ' domains, ' + _r.keywords.length + ' keywords  |  Admin list age: ' + (((gGet(ADMIN_KEY, null) || {}).fetchedAt) ? Math.round((Date.now() - gGet(ADMIN_KEY, null).fetchedAt) / 1000) + 's' : 'none'));
              L.push('Block match now: ' + (_h ? _h.type + ' = ' + _h.rule : 'none') + '  |  Blocked screen: ' + adminBlocked); } catch (e) { L.push('Block diag error: ' + e); }
        L.push('Scan runs on this page: ' + scanDbg.runs + (scanDbg.ts ? '  |  last: ' + Math.round((Date.now() - scanDbg.ts) / 1000) + 's ago' : ''));
        L.push('Last result: ' + scanDbg.why);
        { const lb = gGet('argon_v16_lastblock', null); if (scanDbg.blk || lb) L.push('REPEAT reason' + (scanDbg.blk ? '' : ' (earlier, ' + fmtDT(lb.ts) + ')') + ':\n   ' + (scanDbg.blk || lb.txt)); }
        if (scanDbg.err) L.push('ERROR: ' + scanDbg.err);
        L.push('Survey key: ' + (scanDbg.pk || '-') + '  |  controls: ' + scanDbg.ctrls + '  |  question prints now: ' + scanDbg.fps);
        L.push('Done-guard: ' + (dn && Date.now() - dn.ts < DONE_MS ? 'ACTIVE for ' + Math.round((DONE_MS - (Date.now() - dn.ts)) / 1000) + 's' : 'off'));
        L.push('Session: ' + (mine ? 'page ' + (mine.past1 === false ? '1 (skipped)' : '2+') + (mine.p1full ? ' [single-page promoted]' : '') + ', keys ' + mine.keys.length + ', questions ' + qCountOf(mine) + ', fresh ' + !!mine.fresh + ', deep ' + deepWanted(mine) : 'none yet'));
        alert(L.join('\n'));
    }
    function pageStatus() {
        const pk = extractProjectKey();
        const lk = linkKeyFromUrl(location.href);
        const ik = iframeKeys();
        const mine = loadActive().find(e => e.tabId === tabId) || null;
        const v = evaluate(mine, pk, lk, loadLocks(), loadLog(), ik);
        const lines = [];
        if (SKIP_FIRST_PAGE && mine && mine.past1 === false) {
            lines.push('ℹ️ This is PAGE 1 of the survey. Repeat check starts from page 2 (page 1 is ignored and not saved).');
        } else if (v.block) {
            lines.push('⛔ DUPLICATE: you completed this survey on ' + fmtDT(v.block.ts));
            lines.push('Allowed again after: ' + fmtDT(v.block.ts + lockDaysOf(v.block)));
        } else if (freshReady(mine)) {
            lines.push('✅ NEW survey: no duplicate found (page 2+ checked).');
        } else if (mine) {
            lines.push('⏳ Not enough page-2+ questions seen yet (' + qCountOf(mine) + '/' + MIN_PAGE2_FOR_FRESH + '). No duplicate so far.');
        } else {
            lines.push('ℹ️ No survey session detected on this page yet.');
        }
        if (mine) {
            const el = Date.now() - mine.startedAt;
            lines.push('Timer: ' + fmtDur(el) + (el < FAST_MS ? '  (under 12m: do not finish yet)' : '  (12m+ OK)'));
            lines.push('Started: ' + fmtDT(mine.startedAt));
            lines.push('Project key: ' + (pk || '-') + '  |  Checked questions (page 2+): ' + qCountOf(mine));
            if (mine.topicTxt) lines.push('Topic: ' + mine.topicTxt);
            lines.push('Deep scan: ' + (deepWanted(mine) ? 'ON (until NEW / REPEAT is decided)' : (mine.past1 === false ? 'OFF (page 1)' : 'OFF (decided)')));
            lines.push('Signals read: option sets ' + mine.keys.filter(k => k.startsWith('ao::')).length + ', question prints ' + qCountOf(mine) + ', page/iframe keys ' + mine.keys.filter(k => k.startsWith('id::') || k.startsWith('lk::')).length + ', topic keys ' + mine.keys.filter(k => k.startsWith('tp::')).length);
            lines.push('Matches with saved surveys: ID/link ' + (v.dm || 0) + ', questions ' + (v.qm || 0) + ', option sets ' + (v.ao || 0));
        }
        alert(lines.join('\n'));
    }

    function cmpVer(a, b) {
        const pa = String(a).split('.').map(n => parseInt(n, 10) || 0);
        const pb = String(b).split('.').map(n => parseInt(n, 10) || 0);
        for (let i = 0; i < Math.max(pa.length, pb.length); i++) {
            const d = (pa[i] || 0) - (pb[i] || 0);
            if (d) return d > 0 ? 1 : -1;
        }
        return 0;
    }
    function checkForUpdate() {
        if (typeof GM_xmlhttpRequest !== 'function') { alert('Update check not available.'); return; }
        let cur = '0';
        try { cur = GM_info.script.version || '0'; } catch (e) {}
        notify('🔄 Argon', 'Checking for update…');
        GM_xmlhttpRequest({
            method: 'GET',
            url: SCRIPT_URL + '?t=' + Date.now(),
            anonymous: true, nocache: true, timeout: 20000, responseType: 'text',
            onload: (r) => {
                if (r.status !== 200) { notify('🔄 Argon', 'Update check failed (HTTP ' + r.status + ').'); return; }
                const head = String(r.responseText).slice(0, 5000);
                if (!/==UserScript==/.test(head)) { notify('🔄 Argon', 'Update check failed: not a userscript file.'); return; }
                const m = head.match(/@version\s+([0-9][0-9.]*)/);
                if (!m) { notify('🔄 Argon', 'Update check failed: no version found.'); return; }
                const remote = m[1];
                if (cmpVer(remote, cur) > 0) {
                    notify('⬆️ Argon update', 'New version v' + remote + ' found (you have v' + cur + '). Opening update…', 'positive');
                    try { GM_openInTab(SCRIPT_URL, { active: true, insert: true, setParent: true }); }
                    catch (e) { notify('⬆️ Argon update', 'Could not open the update page.'); }
                } else {
                    notify('✅ Argon', 'You already have the latest version (v' + cur + ').');
                }
            },
            onerror: () => notify('🔄 Argon', 'Update check failed: network error.'),
            ontimeout: () => notify('🔄 Argon', 'Update check failed: timeout.')
        });
    }

    function applyLockDays(n) {
        n = Number(n);
        if (!LOCK_CHOICES.includes(n)) n = 15;
        LOCK_DAYS = n;
        LOCK_MS = n * DAY;
    }
    function syncLockDays() {
        const r = gGet(ADMIN_KEY, null) || {};
        const n = LOCK_CHOICES.includes(Number(r.lockDays)) ? Number(r.lockDays) : 15;
        if (n !== LOCK_DAYS) { applyLockDays(n); registerMenu(true); }
    }

    let hbPauseUntil = 0, hbFails = 0;
    function getEmpName() {
        const n = gGet(NAME_KEY, '');
        return typeof n === 'string' ? n.slice(0, 40) : '';
    }
    function setMyName() {
        const cur = getEmpName();
        const v = prompt('Your employee name / ID (shown in the admin work report):', cur);
        if (v === null) return;
        const clean = v.replace(/[\u0000-\u001f]/g, ' ').trim().slice(0, 40);
        gSet(NAME_KEY, clean);
        alert(clean ? 'Saved: ' + clean : 'Name cleared.');
        hbPauseUntil = 0; hbFails = 0;
        try { sendTrack(); } catch (e) {}
    }

    function scriptVersion() { try { return GM_info.script.version || '?'; } catch (e) { return '?'; } }
    function whyBlocked() {
        const pk = extractProjectKey() || '-', lk = linkKeyFromUrl(location.href) || '-';
        const locks = loadLocks(), log = loadLog();
        const L = [];
        L.push('Script version: ' + scriptVersion());
        L.push('Page project key: ' + pk);
        L.push('Page link key: ' + lk);
        L.push('Blocked now: ' + (blockActive ? 'YES' : 'no'));
        const me = loadActive().find(e => e.tabId === tabId);
        if (SKIP_FIRST_PAGE && me) L.push('Survey page: ' + (me.past1 === false ? 'PAGE 1 (repeat check not active yet)' : 'page 2 or later (repeat check active, deep scan ON)'));
        [pk, lk].forEach(k => {
            const r = locks[k];
            if (r) L.push('LOCK key: ' + k + '\n   done: ' + fmtDT(r.ts) + '  owner project (pk): ' + (r.pk || '(empty)') + '  host: ' + (r.h || '-'));
        });
        const hits = log.filter(r => r && ((normKey(r.projectKey) === pk) || (r.altKeys || []).map(normKey).includes(pk) || (r.linkKey && r.linkKey === lk)));
        hits.slice(0, 3).forEach(r => L.push('LOG ROW done: ' + fmtDT(r.ts) + '\n   link: ' + String(r.link || '').slice(0, 90) + '\n   projectKey: ' + (r.projectKey || '(empty)') + '\n   altKeys: ' + (r.altKeys || []).join(', ')));
        if (blockActive && lastBlock && lastBlock.rec) L.push('Block came from a record done at ' + fmtDT(lastBlock.rec.ts) + ' (owner pk: ' + (lastBlock.rec.pk || '(empty)') + ')');
        if (!locks[pk] && !locks[lk] && !hits.length && blockActive) L.push('No direct key match -> the block came from QUESTION matching (fast / topical rules).');
        if (IS_UT) {
            const lq = tabGet('lastq'), ug = tabGet('utgone');
            L.push('UserTesting: last-question page seen: ' + (lq ? fmtDT(lq.ts) : 'no') + ' | progress bar gone since: ' + (ug ? fmtDT(ug.ts) : 'no'));
        }
        alert(L.join('\n'));
    }
    function adminUnlockHere() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        if (!blockActive || !lastBlock || !lastBlock.rec) { alert('This tab is not showing a repeat block.'); return; }
        const rec = lastBlock.rec, pk = extractProjectKey() || '', lk = linkKeyFromUrl(location.href) || '';
        if (!confirm('Unlock THIS survey only?\nProject: ' + (pk || lk || '?') + '\n(The survey that was really completed on ' + fmtDT(rec.ts) + ' stays locked.)')) return;
        mutateLocks(m => {
            Object.keys(m).forEach(k => {
                const r = m[k];
                if (!r) return;
                if (k === pk || k === lk) { delete m[k]; return; }
                if (r.ts === rec.ts && (k.startsWith('qo::') || k.startsWith('qq::') || k.startsWith('ao::') || k.startsWith('tp::'))) delete m[k];
            });
        });
        mutateLog(a => {
            a.forEach(r => {
                if (!r || r.ts !== rec.ts) return;
                r.altKeys = (r.altKeys || []).filter(k => k !== pk && k !== lk);
                if (r.linkKey && r.linkKey === lk) r.linkKey = '';
                if (pk && r.projectKey === pk) r.unlocked = true;
            });
        });
        clearBlock();
        scheduleScan(200);
        alert('Unlocked. If the red screen is still there, reload the page once.');
    }
    function adminUnlockRemote() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const a = prompt('Unlock a survey for a USER.\nPaste the survey LINK, or the Survey key shown on the red screen (id::decipher::53b/261000):');
        if (!a) return;
        let pk = a.trim();
        if (/^https?:/i.test(pk)) pk = projectKeyFromHref(pk) || linkKeyFromUrl(pk) || '';
        pk = pk.toLowerCase();
        if (!/^(id|lk)::.{3,290}$/.test(pk)) { alert('No survey ID found.'); return; }
        const idRaw = prompt('Access ID of that user (shown on the red screen).\nLeave EMPTY = unlock for EVERY user:', '');
        if (idRaw === null) return;
        const id = idRaw.trim().toLowerCase();
        if (id && !ID_RE.test(id)) { alert('Invalid Access ID.'); return; }
        if (!confirm('UNLOCK ' + pk + '\nFor: ' + (id || 'EVERY user') + '\n\nOnly locks made BEFORE now are cleared. A new completion later locks again.')) return;
        publishChange(cur => {
            const now = Date.now();
            let u = Array.isArray(cur.unlocks) ? cur.unlocks : [];
            u = u.filter(x => x && Number.isFinite(Number(x.ts)) && now - Number(x.ts) < 31 * DAY && !(x.pk === pk && (x.id || '') === id));
            u.push({ pk: pk, id: id, ts: now });
            cur.unlocks = u.slice(-500);
        });
    }
    function adminLockLink() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('Paste the survey link that you COMPLETED:');
        if (!raw) return;
        let u;
        try { u = new URL(raw.trim()); } catch (e) { alert('Not a valid link.'); return; }
        const pk = projectKeyFromHref(u.href) || '', lk = linkKeyFromUrl(u.href) || '';
        if (!pk && !lk) { alert('No survey / project ID found in this link.'); return; }
        const tsRaw = prompt('When did you complete it?  Format: YYYY-MM-DD HH:MM  (empty = now)', '');
        let ts = Date.now();
        if (tsRaw && tsRaw.trim()) {
            const t = new Date(tsRaw.trim().replace(' ', 'T')).getTime();
            if (!Number.isFinite(t) || t > Date.now() + 60000) { alert('Invalid date.'); return; }
            ts = t;
        }
        if (Date.now() - ts >= LOCK_MS) { alert('That date is older than the lock time (' + LOCK_DAYS + ' days). Nothing to lock.'); return; }
        if (!confirm('LOCK this survey as completed?\n' + (pk || lk) + '\nDone: ' + fmtDT(ts) + '\nBlocked until: ' + fmtDT(ts + LOCK_MS))) return;
        const keys = [pk, lk].filter(Boolean), dom = u.hostname.toLowerCase();
        addLocks(keys, 'completed', ts, pk, dom);
        mutateLog(a => {
            a.push({ id: 'm_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6), ts: ts, start: null, end: ts, durMs: null,
                     link: u.href.slice(0, 1000), linkKey: lk, domain: dom, projectKey: pk, altKeys: keys, source: 'Admin manual', status: 'Completed' });
        });
        registerMenu(true);
        alert('Locked: ' + (pk || lk));
    }
    function askNameOnce() {
        try {
            if (!TRACK_URL || getEmpName() || gGet(NAME_ASKED_KEY, false)) return;
            gSet(NAME_ASKED_KEY, true);
            setMyName();
            registerMenu(true);
        } catch (e) {}
    }
    function restoreAccessId() {
        const raw = prompt('Type your OLD Access ID (ask the admin) to restore it.\nCurrent ID: ' + getClientId());
        if (!raw) return;
        const v = raw.trim().toLowerCase();
        if (!ID_RE.test(v)) { alert('Invalid ID format.'); return; }
        if (!confirm('Use Access ID ' + v + ' on this browser?')) return;
        gSet(CLIENT_ID_KEY, v);
        gSet(NAME_SENT_KEY, '');
        hbPauseUntil = 0; hbFails = 0;
        try { refreshAdminList(true); } catch (e) {}
        try { applyGate(); } catch (e) {}
        registerMenu(true);
        try { sendTrack(); } catch (e) {}
        alert('Access ID restored: ' + v);
    }
    function pendingRows() {
        const since = (Number(gGet(SYNC_KEY, 0)) || 0) - 15 * MIN;
        return loadLog().filter(r => Number(r.ts) > since).sort((a, b) => a.ts - b.ts);
    }
    function rowPayload(r) {
        return {
            rid: String(r.id || '').slice(0, 40),
            day: dateKey(Number(r.end || r.ts)),
            s: Number(r.start) || 0,
            e: Number(r.end || r.ts) || 0,
            dur: typeof r.durMs === 'number' ? Math.round(r.durMs) : -1,
            dom: String(r.domain || '').slice(0, 80),
            pk: String(repeatKeyOf(r)).slice(0, 80),
            tp: String(r.topic || '').slice(0, 80),
            st: String(r.status || 'Completed').slice(0, 40),
            src: String(r.source || '').slice(0, 40),
            lnk: r.link ? String(safeLink(r.link)).slice(0, 1000) : ''   // v17.12: survey link (api keys / tokens removed by safeLink) so the admin dashboard can show it
        };
    }
    function buildPayload(rows) {
        let ver = '';
        try { ver = GM_info.script.version || ''; } catch (e) {}
        const now = Date.now();
        const st = licenseStatus();
        return {
            id: getClientId(), ver: ver, name: getEmpName(),
            lic: st === 'active' ? 'ok' : st,
            working: st === 'active' && loadActive().some(e => now - e.updatedAt < 10 * MIN),
            rows: rows.map(rowPayload)
        };
    }
    function sendTrack() {
        if (!TRACK_URL || typeof GM_xmlhttpRequest !== 'function') return;
        const now = Date.now();
        if (now < hbPauseUntil) return;
        const last = Number(gGet(HB_KEY, 0)) || 0;
        const nameDirty = getEmpName() !== String(gGet(NAME_SENT_KEY, ''));
        if (now - last < HEARTBEAT_MS && !(nameDirty && now - last > 20 * 1000)) return;
        gSet(HB_KEY, now);
        const all = pendingRows();
        const batch = all.slice(0, TRACK_MAX_ROWS);
        const sentMax = batch.length ? Number(batch[batch.length - 1].ts) : 0;
        const more = all.length > batch.length;
        const fail = () => {
            hbFails++;
            const wait = Math.min(30 * MIN, Math.pow(2, hbFails) * MIN);
            hbPauseUntil = Date.now() + wait;
            gSet(HB_KEY, Date.now() - HEARTBEAT_MS + wait);
        };
        const go = () => {
            try {
                const sentName = getEmpName();
                GM_xmlhttpRequest({
                    method: 'POST',
                    url: TRACK_URL.replace(/\/+$/, '') + '/hb',
                    headers: { 'Content-Type': 'application/json', 'X-Argon-Key': TRACK_INGEST_KEY },
                    data: JSON.stringify(buildPayload(batch)),
                    anonymous: true, timeout: 15000,
                    onload: (r) => {
                        if (r.status >= 200 && r.status < 300) {
                            hbFails = 0;
                            gSet(NAME_SENT_KEY, sentName);
                            if (sentMax) gSet(SYNC_KEY, Math.max(sentMax, Number(gGet(SYNC_KEY, 0)) || 0));
                            if (more) gSet(HB_KEY, Date.now() - HEARTBEAT_MS + 2 * MIN);
                        } else fail();
                    },
                    onerror: fail, ontimeout: fail
                });
            } catch (e) { fail(); }
        };
        if (typeof window.requestIdleCallback === 'function') window.requestIdleCallback(go, { timeout: 3000 });
        else setTimeout(go, 0);
    }
    function trackInit() {
        if (!TRACK_URL) return;
        /* v17.12: one-time full resync - send the whole saved history (31 days) again so the new server dashboard has the old rows + links too */
        try { if (!gGet('argon_v17_backfill', false)) { gSet(SYNC_KEY, 0); gSet(HB_KEY, 0); gSet('argon_v17_backfill', true); } } catch (e) {}
        setTimeout(sendTrack, 4000 + Math.floor(Math.random() * 4000));
        setInterval(sendTrack, 60 * 1000);
    }
    function trackInfo() {
        if (!TRACK_URL) { alert('Usage reporting: OFF'); return; }
        const pend = pendingRows();
        const last = Number(gGet(HB_KEY, 0)) || 0;
        alert('Usage reporting: ON (every 6 hours)\n' +
              'Access status of this browser: ' + licenseStatus().toUpperCase() + '\n' +
              'Last report: ' + (last ? fmtDT(last) : 'never') + '\n' +
              'Next report: ' + (last ? fmtDT(last + HEARTBEAT_MS) : 'soon') + '\n' +
              'Survey records waiting to be sent: ' + pend.length + '\n\nExample of what is sent:\n' +
              JSON.stringify(buildPayload(pend.slice(0, 1)), null, 1) +
              '\n\nNOT sent: full page URLs, survey questions or answers.\nNothing is stored in your browser except two timestamps and your name.');
    }

    function trackAdminGet(path, cb) {
        const t = gGet(TRACK_TOKEN_KEY, '');
        if (!TRACK_URL) { cb(0, null, 'TRACK_URL is not set in the script.'); return; }
        if (!t) { cb(0, null, 'No tracking admin token. Use "ADMIN: Set tracking token" first.'); return; }
        GM_xmlhttpRequest({
            method: 'GET',
            url: TRACK_URL.replace(/\/+$/, '') + path,
            headers: { 'Authorization': 'Bearer ' + t },
            anonymous: true, nocache: true, timeout: 20000, responseType: 'text',
            onload: r => cb(r.status, r.responseText, ''),
            onerror: () => cb(0, null, 'Network error.'),
            ontimeout: () => cb(0, null, 'Timeout.')
        });
    }
    function trackErr(st, err) {
        if (err) { alert(err); return true; }
        if (st === 401 || st === 403) { alert('Server refused the token (HTTP ' + st + ').'); return true; }
        if (st !== 200) { alert('Server error HTTP ' + st); return true; }
        return false;
    }
    function adminSetTrackToken() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const t = prompt('Paste the tracking ADMIN token (stored only in this browser):');
        if (!t) return;
        gSet(TRACK_TOKEN_KEY, t.trim());
        alert('Tracking token saved in this browser only.');
    }
    function accessStatusOf(id) {
        const lic = licenseInfo();
        if (lic.blocked.includes(id)) return 'Blocked';
        if (lic.active.includes(id)) return 'Allowed';
        return lic.enforce ? 'Pending' : 'Open (license check OFF)';
    }
    function adminSetLockDays(n) {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        if (!LOCK_CHOICES.includes(n)) return;
        if (!confirm('Set the repeat-block time to ' + n + ' days for ALL users?')) return;
        publishChange(cur => {
            if (Number(cur.lockDays) === n) { alert('Already ' + n + ' days.'); return false; }
            cur.lockDays = n;
        });
    }

    function registerMenu(force) {
        if (typeof GM_registerMenuCommand !== 'function') return;
        const n = todaysRows().length;
        const adm = adminUnlocked();
        const st = licenseStatus();
        if (!force && n === menuCount && statusLabel === menuStatus && adm === menuAdm && st === menuLic) return;
        if (typeof GM_unregisterMenuCommand === 'function') {
            menuIds.forEach(id => { try { GM_unregisterMenuCommand(id); } catch (e) {} });
        } else if (menuIds.length) {
            return;
        }
        menuIds = [];
        menuCount = n;
        menuStatus = statusLabel;
        menuAdm = adm;
        menuLic = st;
        const cmd = (label, fn) => menuIds.push(GM_registerMenuCommand(label, fn));
        const active = st === 'active';
        const cid = getClientId();

        if (!active) {
            const line = st === 'blocked'
                ? '⛔ BLOCKED by admin: all features are off'
                : (isExpiredId(cid) ? '⏰ SUBSCRIPTION EXPIRED: pay the admin to renew (features are off)' : '🟡 PENDING: waiting for admin approval (features are off)');
            cmd(line, () => alert(line + '\n\n' + (getEmpName() ? 'Name: ' + getEmpName() + '\n' : '') + 'Your Access ID: ' + cid + '\n\nGive this ID to the admin.' +
                (st === 'pending' ? '\nAfter approval the features start within about 5-10 minutes.' : '')));
        } else {
            if (statusLabel) cmd(statusLabel, statusKind === 'error' ? scanDebug : pageStatus);
            cmd('🩺 Scan debug (why no status?)', scanDebug);
            cmd('🧾 Last Lootwalls result', showLastLoot);
            cmd('📥 Download today\'s spreadsheet (' + n + ')', () => {
                const rows = todaysRows();
                if (!rows.length) { alert('No completed survey recorded today.'); return; }
                downloadRows(rows, 'completed_surveys_' + dateKey(Date.now()) + '.csv');
            });
            cmd('📥 Download last ' + LOCK_DAYS + ' days', () => {
                const since = Date.now() - LOCK_DAYS * DAY;
                const rows = loadLog().filter(r => r.ts >= since).sort((a, b) => a.ts - b.ts);
                if (!rows.length) { alert('No completed survey in the last ' + LOCK_DAYS + ' days.'); return; }
                downloadRows(rows, 'completed_surveys_last_' + LOCK_DAYS + '_days.csv');
            });
            cmd('📥 Download everything saved', () => {
                const rows = loadLog().sort((a, b) => a.ts - b.ts);
                if (!rows.length) { alert('Nothing saved yet.'); return; }
                downloadRows(rows, 'completed_surveys_all.csv');
            });
            cmd('💾 Backup (JSON: locks + log)', () => {
                const data = { v: 12, exportedAt: Date.now(), locks: gGet(LOCKS_KEY, {}), log: gGet(LOG_KEY, []) };
                downloadBlob(JSON.stringify(data, null, 1), 'application/json;charset=utf-8;', 'argon_backup_' + dateKey(Date.now()) + '.json');
            });
            cmd('📤 Import backup (merge from other browser)', importBackup);
        }
        cmd('ℹ️ Argon version ' + scriptVersion() + ' (running now)', () => alert('Running version: ' + scriptVersion() + '\nIf you see this script TWICE in the Tampermonkey dashboard, delete the old copy.'));
        if (active) cmd('🔍 Why is this page blocked?', whyBlocked);
        if (active) cmd('🧾 Blocked history (last 50)', showBlockHistory);
        cmd('⬆️ Check for script update', checkForUpdate);
        cmd('ℹ️ Usage reporting info', trackInfo);
        if (TRACK_URL) cmd('👤 Set my name / employee ID' + (getEmpName() ? ' (' + getEmpName() + ')' : ' (not set)'), () => { setMyName(); registerMenu(true); });

        if (active || adm) {
            const ar = gGet(ADMIN_KEY, null);
            const lbl = ar ? '🛡️ Admin list v' + ar.v + ' (' + (ar.domains || []).length + ' domains, ' + (ar.keywords || []).length + ' keywords, ' + (ar.surveys || []).length + ' surveys, ' + (ar.allow || []).length + ' allowed, ' + (ar.logos || []).length + ' logos)' : '🛡️ Admin list: not downloaded yet';
            cmd(lbl, () => alert(lbl));
        }
        cmd('🔄 Refresh admin list now', () => refreshAdminList(true, (m) => alert(m)));
        {
            const lic = licenseInfo();
            const stTxt = st === 'active' ? (lic.enforce ? 'Active ✅' + (lic.expiry[cid] ? ' until ' + fmtDT(lic.expiry[cid]) : '') : 'Active, license check OFF') : st === 'blocked' ? 'BLOCKED ❌' : 'PENDING 🟡';
            const nmv = getEmpName();
            cmd('👤 ' + (nmv ? 'Name: ' + nmv : 'Name NOT set (click to set)'), () => { setMyName(); registerMenu(true); });
            const lbl = '🔑 Access ID: ' + cid + ' (' + stTxt + ')';
            cmd(lbl, () => alert((nmv ? 'Name: ' + nmv + '\n' : '') + lbl));
            cmd('♻️ Restore my old Access ID', restoreAccessId);
        }
        if (adm) {
            const lic = licenseInfo();
            cmd('🔓 ADMIN: Unlock this survey (false block)', adminUnlockHere);
            cmd('🔒 ADMIN: Lock a completed survey (paste link)', adminLockLink);
            cmd('🌐 ADMIN: Unlock a survey for a USER (remote)', adminUnlockRemote);
            cmd('🚫 ADMIN: Block a survey (paste link)', adminBlockSurvey);
            cmd('🚫 ADMIN: Block ALL under a link path (prefix)', adminBlockPrefix);
            cmd('✅ ADMIN: Allow survey/domain (ignore blocklist)', adminAllow);
            cmd('➕ ADMIN: Add domain', () => adminAddRule('d'));
            cmd('➕ ADMIN: Add keyword', () => adminAddRule('k'));
            cmd('🔁 ADMIN: Add SAME-TOPIC domain', adminAddSameTopic);
            cmd('➖ ADMIN: Remove SAME-TOPIC domain', adminRemoveSameTopic);
            cmd('🔤 ADMIN: Add EXACT word (link / domain / path)', adminAddWord);
            cmd('🖼️ ADMIN: Add logo from this page', adminAddLogo);
            cmd('➖ ADMIN: Remove rule', adminRemoveRule);
            cmd('💬 ADMIN: Set block message', adminSetMessage);
            cmd('📋 ADMIN: View all rules', adminViewRules);
            cmd('🔑 ADMIN: Set GitHub token', adminSetToken);
            cmd('🟡 ADMIN: Pending IDs (new users)', () => openLicensePanel('pending'));
            cmd('🟢 ADMIN: Admin Allow List (' + lic.active.length + ')', () => openLicensePanel('allow'));
            cmd('🔴 ADMIN: Admin Block List (' + lic.blocked.length + ')', () => openLicensePanel('block'));
            cmd('🔁 ADMIN: Toggle license enforcement (now ' + (lic.enforce ? 'ON' : 'OFF') + ')', adminToggleLicenseEnforce);
            cmd('✅ ADMIN: Allow an ID by typing it', adminActivateId);
            cmd('❌ ADMIN: Remove an ID from both lists', adminRevokeId);
            cmd('📋 ADMIN: View license list', adminViewLicense);
            LOCK_CHOICES.forEach(k => cmd(
                (LOCK_DAYS === k ? '✅ ' : '🗓️ ') + 'ADMIN: Repeat block ' + k + ' days' + (LOCK_DAYS === k ? ' (current)' : ''),
                () => adminSetLockDays(k)));
            cmd('🔑 ADMIN: Set tracking token', adminSetTrackToken);
            cmd('📊 ADMIN: Open user history dashboard', () => { try { GM_openInTab(TRACK_URL, { active: true, insert: true, setParent: true }); } catch (e) { window.open(TRACK_URL, '_blank'); } });
            cmd('🚪 ADMIN: Logout', adminLogout);
        } else {
            cmd('🔐 Admin login', adminLogin);
        }
    }

    /* =====================================================================
     * ADMIN BLOCKLIST (local + remote JSON, data only)
     * ===================================================================== */
    let adminBlocked = false, adminHostEl = null, adminHit = null, adminHref = '', adminRetryOn = false, adminBlockVer = 0;
    let curStatus = 'pending', linkTick = 0;

    const ID_RE = /^[a-f0-9]{8,20}$/;

    function cleanList(a, kind) {
        if (!Array.isArray(a)) return [];
        const out = [];
        for (const x of a.slice(0, 3000)) {
            if (typeof x !== 'string') continue;
            let s = x.trim().toLowerCase();
            if (kind === 'd') {
                s = s.replace(/^https?:\/\//, '').replace(/^www\./, '').split('/')[0];
                if (!/^[a-z0-9-]+(\.[a-z0-9-]+)+$/.test(s)) continue;
            } else if (s.length < 3 || s.length > 100) continue;
            if (!out.includes(s)) out.push(s);
        }
        return out;
    }
    function cleanIds(a) {
        if (!Array.isArray(a)) return [];
        const out = [];
        for (const x of a) {
            if (typeof x !== 'string') continue;
            const s = x.trim().toLowerCase();
            if (ID_RE.test(s) && !out.includes(s)) out.push(s);
            if (out.length >= 2000) break;
        }
        return out;
    }
    function cleanLogos(a) {
        const out = [];
        if (!Array.isArray(a)) return out;
        for (const x of a.slice(0, 200)) {
            if (!x || typeof x.h !== 'string' || !/^[a-f0-9]{64}$/.test(x.h)) continue;
            out.push({ n: String(x.n || 'logo').replace(/[\u0000-\u001f]/g, ' ').slice(0, 40), h: x.h });
        }
        return out;
    }
    function cleanUnlocks(a) {
        const out = [];
        if (!Array.isArray(a)) return out;
        for (const x of a.slice(0, 600)) {
            if (!x || typeof x.pk !== 'string') continue;
            const pk = x.pk.trim().toLowerCase().slice(0, 300);
            const id = (typeof x.id === 'string' && ID_RE.test(x.id.trim().toLowerCase())) ? x.id.trim().toLowerCase() : '';
            const ts = Number(x.ts);
            if (!/^(id|lk)::/.test(pk) || !Number.isFinite(ts)) continue;
            out.push({ pk: pk, id: id, ts: ts });
        }
        return out;
    }
    function adminUnlockList() { const r = gGet(ADMIN_KEY, null) || {}; return Array.isArray(r.unlocks) ? r.unlocks : []; }
    /* v17.05: SUBSCRIPTION. license.expiry = { "<accessId>": <end time in ms> }. No entry = never expires. */
    function cleanExpiry(o) {
        const out = {};
        if (!o || typeof o !== 'object' || Array.isArray(o)) return out;
        let n = 0;
        for (const k of Object.keys(o)) {
            if (++n > 3000) break;
            const id = String(k).trim().toLowerCase();
            const t = Number(o[k]);
            if (ID_RE.test(id) && Number.isFinite(t) && t > 0) out[id] = t;
        }
        return out;
    }
    function cleanNames(o) {
        const out = {};
        if (!o || typeof o !== 'object' || Array.isArray(o)) return out;
        let n = 0;
        for (const k of Object.keys(o)) {
            if (++n > 3000) break;
            const id = String(k).trim().toLowerCase();
            if (!ID_RE.test(id) || typeof o[k] !== 'string') continue;
            const v = o[k].replace(/[\u0000-\u001f]/g, ' ').trim().slice(0, 40);
            if (v) out[id] = v;
        }
        return out;
    }
    /* v16.22: exact-survey block list. Entries look like id::qualtrics::sv_xxx, lk::host/path/id or u::host/path */
    function cleanSurveys(a) {
        const out = [];
        if (!Array.isArray(a)) return out;
        for (const x of a.slice(0, 2000)) {
            if (typeof x !== 'string') continue;
            const s = x.trim().toLowerCase().slice(0, 300);
            if (!/^(id|lk|u|p)::.{3,}$/.test(s)) continue;
            if (!out.includes(s)) out.push(s);
        }
        return out;
    }
    /* v16.23: ALLOW list: anything matching here ignores the whole blocklist. Entries: d::domain, id::, lk::, u::, p::host/path-prefix */
    function cleanAllow(a) {
        const out = [];
        if (!Array.isArray(a)) return out;
        for (const x of a.slice(0, 2000)) {
            if (typeof x !== 'string') continue;
            const s = x.trim().toLowerCase().slice(0, 300);
            if (!/^(d|id|lk|u|p)::.{3,}$/.test(s)) continue;
            if (!out.includes(s)) out.push(s);
        }
        return out;
    }
    function parseAdminList(text) {
        let d;
        try { d = JSON.parse(text); } catch (e) { return null; }
        if (!d || typeof d !== 'object') return null;
        const lic = (d.license && typeof d.license === 'object') ? d.license : {};
        return {
            v: Number(d.version) || 0,
            msg: typeof d.message === 'string' ? d.message.slice(0, 300) : '',
            domains: cleanList(d.domains, 'd'),
            sameTopic: cleanList(d.sameTopic, 'd'),   // v17.10
            keywords: cleanList(d.keywords, 'k'),
            words: cleanList(d.words, 'k'),   // v16.99: EXACT-WORD rules (whole word in link / domain / path)
            surveys: cleanSurveys(d.surveys),
            allow: cleanAllow(d.allow),
            license: {
                enforce: !!lic.enforce,
                active: cleanIds(lic.active),
                blocked: cleanIds(lic.blocked),
                names: cleanNames(lic.names),
                expiry: cleanExpiry(lic.expiry)   // v17.05: per-ID subscription end time (ms)
            },
            unlocks: cleanUnlocks(d.unlocks),
            logos: cleanLogos(d.logos),
            lockDays: LOCK_CHOICES.includes(Number(d.lockDays)) ? Number(d.lockDays) : 15,
            fetchedAt: Date.now()
        };
    }
    let _arRaw = null, _arVal = null;
    function adminRules() {   // v16.63: cached by the raw stored value (the check now runs many times per second)
        let raw = null; try { raw = GM_getValue(ADMIN_KEY, null); } catch (e) {}
        if (_arVal && typeof raw === 'string' && raw === _arRaw) return _arVal;
        _arVal = adminRulesBuild();
        _arRaw = (typeof raw === 'string') ? raw : null;
        return _arVal;
    }
    function adminRulesBuild() {
        const r = gGet(ADMIN_KEY, null) || {};
        const uniq = (a) => Array.from(new Set(a));
        return {
            v: r.v || 0,
            msg: r.msg || '',
            domains: uniq(BUILTIN_BLOCK.domains.concat(r.domains || [])),
            keywords: uniq(BUILTIN_BLOCK.keywords.concat(r.keywords || [])).filter(k => !/^[a-z0-9.-]+(\/[^:\s]*)?::/.test(k)),
            /* v16.50: HOST-SCOPED keywords "domain.com::word" - checked only on that domain (title + visible text), never elsewhere */
            hostKeywords: uniq((r.keywords || []).map(k => { const m = /^([a-z0-9.-]+)::(.{3,})$/.exec(String(k)); return (m && hostIs(m[1])) ? m[2].trim() : ''; }).filter(Boolean)),
            /* v17.00: HOST + PATH scoped keywords "domain.com/e/123::word" - checked only on that domain AND only while the page path is that path (or under it) */
            hostPathKeywords: (r.keywords || []).map(k => { const m = /^([a-z0-9.-]+)(\/[^:\s]*)::(.{3,})$/.exec(String(k)); return (m && hostIs(m[1])) ? { p: m[2].toLowerCase().replace(/\/+$/, ''), w: m[3].trim() } : null; }).filter(Boolean),
            logos: r.logos || [],
            words: Array.isArray(r.words) ? uniq(r.words) : [],   // v16.99
            surveys: Array.isArray(r.surveys) ? r.surveys : [],
            allow: Array.isArray(r.allow) ? r.allow : []
        };
    }

    function licenseInfo() {
        const r = gGet(ADMIN_KEY, null) || {};
        const l = (r.license && typeof r.license === 'object') ? r.license : {};
        return {
            enforce: !!l.enforce,
            active: Array.isArray(l.active) ? l.active : [],
            blocked: Array.isArray(l.blocked) ? l.blocked : [],
            names: (l.names && typeof l.names === 'object' && !Array.isArray(l.names)) ? l.names : {},
            expiry: (l.expiry && typeof l.expiry === 'object' && !Array.isArray(l.expiry)) ? l.expiry : {}
        };
    }
    /* v17.05: true when this ID is in the Allow list but its subscription end time has passed */
    function isExpiredId(id, lic) {
        lic = lic || licenseInfo();
        const t = Number(lic.expiry[id]);
        return !!(t && Date.now() >= t);
    }
    /* v17.05: Allow list AND not expired */
    function isActiveId(id, lic) {
        lic = lic || licenseInfo();
        return lic.active.includes(id) && !isExpiredId(id, lic);
    }
    function getClientId() {
        let id = gGet(CLIENT_ID_KEY, null);
        if (id && typeof id === 'string') return id;
        id = Array.from(crypto.getRandomValues(new Uint8Array(6))).map(b => b.toString(16).padStart(2, '0')).join('');
        gSet(CLIENT_ID_KEY, id);
        return id;
    }
    function licenseStatus() {
        if (FAIL_CLOSED_NO_LIST && !gGet(ADMIN_KEY, null)) return 'pending';
        const lic = licenseInfo(), id = getClientId();
        if (lic.blocked.includes(id)) return 'blocked';
        if (!lic.enforce) return 'active';
        return isActiveId(id, lic) ? 'active' : 'pending';   // v17.05: expired subscription = pending again
    }

    /* ---------- keyword matching (v15.6) ---------- Normal keywords: (see CHANGELOG.txt) */
    const kwReCache = {};
    function kwWordRe(k) {
        if (!kwReCache[k]) {
            const toks = String(k).toLowerCase().split(/[^\p{L}\p{N}]+/u).filter(Boolean);
            const esc = toks.length > 1
                ? toks.map(t => t.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('[^\\p{L}\\p{N}]*')   // v16.61: "big village" = big-village = bigvillage = big_village
                : k.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
            kwReCache[k] = new RegExp('(?:^|[^\\p{L}\\p{N}])' + esc + '(?:$|[^\\p{L}\\p{N}])', 'u');
        }
        return kwReCache[k];
    }
    const STRICT_KW = new Set(['lucid', 'attest', 'potentia', 'gfk']);
    function kwHas(text, k) { return STRICT_KW.has(k) ? kwWordRe(k).test(text) : text.includes(k); }
    /* v16.60: inside a URL (the page's own link, iframe src, every <a href>) a blocked word is matched ANYWHERE in the link (h (see CHANGELOG.txt) */
    /* v16.70: false = NO exceptions. Every blocked word matches as a plain substring in URLs, links and the tab title (lucide, (see CHANGELOG.txt) */
    const LOOKALIKE_ALLOW = false;
    const URL_KW_RE = {
        lucid:    /lucid(?!e)/,
        attest:   /attest(?!ation)/,
        potentia: /potentia(?!l)/,
        gfk:      /(?:^|[^\p{L}\p{N}])gfk/u
    };
    const urlKwCache = {};
    function kwHasUrl(text, k) {
        if (LOOKALIKE_ALLOW && URL_KW_RE[k]) return URL_KW_RE[k].test(text);
        let re = urlKwCache[k];
        if (re === undefined) {
            const toks = String(k).toLowerCase().split(/[^a-z0-9]+/).filter(Boolean);
            /* v16.61: a keyword with spaces / dots / dashes ("big village", "gfk 0", "strat.7.audiences") matches the link however the (see CHANGELOG.txt) */
            re = (toks.length > 1) ? new RegExp(toks.map(t => t.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('[^a-z0-9]*')) : null;
            urlKwCache[k] = re;
        }
        return re ? re.test(text) : text.includes(String(k).toLowerCase());
    }
    /* v16.61: decode a link completely (double / triple encoded redirect parameters too) */
    function deepDecode(s) {
        let cur = String(s || '');
        for (let i = 0; i < 4; i++) {
            let nxt;
            try { nxt = decodeURIComponent(cur); } catch (e) { try { nxt = unescape(cur); } catch (e2) { break; } }
            if (nxt === cur) break;
            cur = nxt;
        }
        return cur;
    }
    /* a blocked DOMAIN (or domain/path) written ANYWHERE in the link: host, path, query value, #hash, redirect parameter */
    const domReCache = {};
    function domainInText(full, d) {
        let re = domReCache[d];
        if (re === undefined) {
            const dd = String(d || '').toLowerCase().replace(/^https?:\/\//, '').replace(/^www\./, '').replace(/\/+$/, '');
            re = dd.length >= 5 ? new RegExp('(?:^|[^a-z0-9-])' + dd.replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '(?![a-z0-9])') : null;
            domReCache[d] = re;
        }
        return !!re && re.test(full);
    }
    /* http(s) links written INSIDE the query / hash of a link (redirect wrappers such as google.com/url?q=https://...) */
    function embeddedUrls(full) {
        const out = [];
        const i = Math.min.apply(null, ['?', '#'].map(c => { const x = full.indexOf(c); return x < 0 ? 1e9 : x; }));
        if (i >= 1e9) return out;
        const m = full.slice(i).match(/https?:\/\/[^\s"'<>&]+/g);
        return m ? m.slice(0, 6) : out;
    }

    function surveyKeysOf(urlStr) {
        const out = [];
        try {
            const u = new URL(urlStr);
            const h = u.hostname.toLowerCase().replace(/^www\./, '');
            const a = projectKeyFromHref(urlStr); if (a) out.push(a);
            const b = linkKeyFromUrl(urlStr); if (b) out.push(b);
            const p = u.pathname.replace(/\/+$/, '').toLowerCase();
            if (p.length > 1) out.push('u::' + h + p);
        } catch (e) {}
        return out;
    }
    function hostPathOf(urlStr) {
        const u = new URL(urlStr);
        return u.hostname.toLowerCase().replace(/^www\./, '') + u.pathname.replace(/\/+$/, '').toLowerCase();
    }
    function prefixHit(urlStr, list) {
        try {
            const hp = hostPathOf(urlStr);
            return (list || []).find(e => typeof e === 'string' && e.startsWith('p::') && (hp === e.slice(3) || hp.startsWith(e.slice(3) + '/'))) || null;
        } catch (e) { return null; }
    }
    /* v16.23: true when this URL is on the admin ALLOW list (blocklist is ignored for it) */
    function urlAllowed(urlStr, rules) {
        try {
            rules = rules || adminRules();
            const al = rules.allow;
            if (!al || !al.length) return false;
            const u = new URL(urlStr);
            const h = u.hostname.toLowerCase();
            if (al.some(e => e.startsWith('d::') && (h === e.slice(3) || h.endsWith('.' + e.slice(3))))) return true;
            if (surveyKeysOf(urlStr).some(k => al.includes(k))) return true;
            return !!prefixHit(urlStr, al);
        } catch (e) { return false; }
    }
    function matchAdmin(urlStr, rules, depth) {
        try {
            depth = depth || 0;
            const u = new URL(urlStr);
            const h = u.hostname.toLowerCase().replace(/^www\./, '');
            rules = rules || adminRules();
            const full = deepDecode(urlStr).toLowerCase();
            if (hostInList(h, NON_SURVEY_HOSTS)) {
                /* v16.61: the wrapper host itself is never blocked, but a blocked link written inside it (google.com/url?q=https://...lucidhq.com) is */
                if (depth < 2) for (const e of embeddedUrls(full)) { const r = matchAdmin(e, rules, depth + 1); if (r) return r; }
                return null;
            }
            if (urlAllowed(urlStr, rules)) return null;
            const hp = h + u.pathname.toLowerCase().replace(/\/+$/, '');
            /* 1) domain of the link (a rule with a path, e.g. "ex-plorsurvey.com/survey", is matched as host + path prefix) */
            const d = rules.domains.find(x0 => {
                const x = String(x0 || '').toLowerCase().replace(/^https?:\/\//, '').replace(/^www\./, '').replace(/\/+$/, '');
                if (!x) return false;
                if (x.indexOf('/') >= 0) return hp === x || hp.startsWith(x + '/');
                return h === x || h.endsWith('.' + x);
            });
            if (d) return { type: 'domain', rule: d, msg: rules.msg };
            if (rules.surveys && rules.surveys.length) {
                const sk = surveyKeysOf(urlStr).find(k => rules.surveys.includes(k)) || prefixHit(urlStr, rules.surveys);
                if (sk) return { type: 'survey', rule: sk, msg: rules.msg };
            }
            /* 2) a blocked domain written ANYWHERE in the link (query value, redirect parameter, #hash) */
            const d2 = rules.domains.find(x => domainInText(full, x));
            if (d2) return { type: 'domain in link', rule: d2, msg: rules.msg };
            /* 3) a blocked keyword ANYWHERE in the fully decoded link */
            const k = rules.keywords.find(x => kwHasUrl(full, x));
            if (k) return { type: 'keyword', rule: k, msg: rules.msg };
            /* v16.99: EXACT WORD (whole word only, "lucid" matches lucid.com, /lucid/, ?src=lucid but NOT lucidhq / lucide) in host, path, query, #hash */
            const w = (rules.words || []).find(x => kwWordRe(x).test(full));
            if (w) return { type: 'exact word', rule: w, msg: rules.msg };
            /* 4) the same keyword inside an http(s) link carried in a parameter */
            if (depth < 2) for (const e of embeddedUrls(full)) { const r = matchAdmin(e, rules, depth + 1); if (r) return r; }
        } catch (e) {}
        return null;
    }

    function linkPageBlockAllowed() {
        return LINK_BLOCK_PAGE && (LINK_PAGE_BLOCK_ON_ROUTERS || !(isRouterDomain || hostIs('lootwalls.com')));
    }
    const LINK_ATTRS = ['src', 'href', 'action', 'formaction', 'data-href', 'data-url', 'data-uri', 'data-link', 'data-redirect', 'data-redirect-url', 'data-survey-url', 'data-target-url', 'data-src-url'];
    const linkVerdict = new Map();
    let linkVerdictRules = null;
    /* v16.72: a link value can be a script ("javascript:window.open('https://...')" or an onclick body). Pull the real http(s) links out of it. */
    function linkCandidates(v) {
        if (/^\s*javascript:/i.test(v) || (/[(;]/.test(v) && /https?:\/\//i.test(v) && !/^\s*https?:\/\//i.test(v))) {
            const m = String(v).replace(/\\\//g, '/').match(/https?:\/\/[^\s"'<>)\\]+/gi);
            return m ? m.slice(0, 5) : [];
        }
        return [v];
    }
    function scanLinksIn(roots) {
        const rules = adminRules();
        if (linkVerdictRules !== rules) { linkVerdict.clear(); linkVerdictRules = rules; }
        if (!rules.domains.length && !rules.keywords.length && !(rules.words && rules.words.length) && !(rules.surveys && rules.surveys.length)) return null;
        let n = 0;
        const seen = new Set();
        for (const r of roots) {
            let as;
            try { as = r.querySelectorAll('iframe[src], frame[src], a[href], area[href], form[action], [formaction], [data-href], [data-url], [data-uri], [data-link], [data-redirect], [data-redirect-url], [data-survey-url], [data-target-url], [data-src-url], [onclick*="http"]'); } catch (e) { continue; }
            for (const a of as) {
                if (++n > LINK_SCAN_MAX) return null;
                const vals = [];
                for (const at of LINK_ATTRS) {
                    let v0 = null;
                    try { v0 = a.getAttribute(at); } catch (e) {}
                    if (v0 && typeof v0 === 'string' && v0.length >= 3) vals.push(v0);   // v16.72: was < 8, so "/lucid" was never checked
                }
                try { const oc = a.getAttribute('onclick'); if (oc && oc.length > 8) vals.push(oc); } catch (e) {}
                for (const v0 of vals) {
                    for (const v of linkCandidates(v0)) {
                        let href = v;
                        try { href = new URL(v, location.href).href; } catch (e) { continue; }   // relative links are resolved
                        if (!/^https?:/i.test(href) || seen.has(href)) continue;
                        seen.add(href);
                        let hit;
                        if (linkVerdict.has(href)) hit = linkVerdict.get(href);
                        else { hit = matchAdmin(href, rules); if (linkVerdict.size > 6000) linkVerdict.clear(); linkVerdict.set(href, hit); }
                        if (hit) return { type: 'link ' + hit.type, rule: hit.rule, msg: hit.msg };
                    }
                }
            }
        }
        return null;
    }

    function kwFindWord(text, rules) {
        if (!text) return null;
        return rules.keywords.find(k => kwWordRe(k).test(text)) || null;
    }
    /* v16.70: plain substring match (no look-alike exceptions) - used for the tab title */
    function kwFindSub(text, rules) {
        if (!text) return null;
        return rules.keywords.find(k => kwHasUrl(text, k)) || null;
    }
    function kwFindLoose(text, rules) {
        if (!text) return null;
        return rules.keywords.find(k => kwHas(text, k)) || null;
    }
    function topPageText(max) {
        let out = '';
        try {
            const w = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT, {
                acceptNode: (n) => {
                    const p = n.parentElement;
                    if (!p) return NodeFilter.FILTER_REJECT;
                    const t = p.tagName;
                    if (t === 'SCRIPT' || t === 'STYLE' || t === 'NOSCRIPT' || t === 'TEMPLATE') return NodeFilter.FILTER_REJECT;
                    return NodeFilter.FILTER_ACCEPT;
                }
            });
            let n;
            while ((n = w.nextNode()) && out.length < max) {
                const v = n.nodeValue;
                if (v && v.trim()) out += v.trim() + ' ';
            }
        } catch (e) {}
        return out.slice(0, max).toLowerCase();
    }

    /* v16.51: HOST-SCOPED keywords ("domain.com::word"): (see CHANGELOG.txt) */
    const HOST_KW_PAGES = 4;
    function scanHostKeywords(rules) {
        try {
            let curPath = ''; try { curPath = location.pathname.toLowerCase().replace(/\/+$/, ''); } catch (e) {}
            const hk = (rules.hostKeywords || []).concat((rules.hostPathKeywords || []).filter(e => curPath === e.p || curPath.startsWith(e.p + '/')).map(e => e.w));
            if (!hk.length || !document.body || isRouterDomain || hostIs('lootwalls.com')) return null;
            const body = topPageText(30000);
            if (!body.trim()) return null;
            const sig = hashStr(body.slice(0, 1500), 7);
            const sk = host + location.pathname;
            let st = tabGet('hkp');
            if (!st || st.k !== sk || !Array.isArray(st.s)) st = { k: sk, s: [] };
            let inFirst = st.s.includes(sig);
            if (!inFirst && st.s.length < HOST_KW_PAGES) { st.s.push(sig); tabSet('hkp', st); inFirst = true; }
            if (!inFirst) return null;
            const k = kwFindWord((String(document.title || '').toLowerCase() + ' ' + body), { keywords: hk });
            return k ? { type: 'keyword (this domain, first ' + HOST_KW_PAGES + ' pages)', rule: k, msg: rules.msg } : null;
        } catch (e) { return null; }
    }

    let visualCache = { href: '', ts: 0, hit: null };
    function scanVisualKeywords(rules) {
        if ((!rules.keywords.length && !(rules.hostKeywords || []).length && !(rules.hostPathKeywords || []).length) || !document.body) return null;
        if (isRouterDomain || hostIs('lootwalls.com')) return null;

        const now = Date.now();
        if (visualCache.href === location.href && now - visualCache.ts < VISUAL_CACHE_MS) return visualCache.hit;

        let hit = null;
        const found = (type, k) => { if (k && !hit) hit = { type: type, rule: k, msg: rules.msg }; };
        const low = (s) => decodeSafe(String(s || '').slice(0, 400)).toLowerCase();

        // 1) page title, meta, favicon
        try {
            found('page title keyword', LOOKALIKE_ALLOW ? kwFindWord(low(document.title), rules) : kwFindSub(low(document.title), rules));
            document.querySelectorAll('meta[property="og:site_name"],meta[property="og:title"],meta[property="og:image"],meta[name="application-name"]')
                .forEach(m => found('meta keyword', kwFindLoose(low(m.getAttribute('content')), rules)));
            document.querySelectorAll('link[rel*="icon"]')
                .forEach(l => found('favicon keyword', kwFindLoose(low(l.href), rules)));
        } catch (e) {}

        // 2) images (src, alt, title, class, id, name)
        if (!hit) {
            try {
                const imgs = document.querySelectorAll('img');
                const maxImg = Math.min(imgs.length, VISUAL_IMG_SCAN_MAX);
                for (let i = 0; i < maxImg && !hit; i++) {
                    const img = imgs[i];
                    const meta = low([
                        img.currentSrc, img.getAttribute('src'), img.getAttribute('data-src'),
                        img.getAttribute('data-lazy-src'), img.getAttribute('data-original'),
                        img.alt, img.title, img.getAttribute('aria-label'),
                        img.className, img.id, img.getAttribute('name')
                    ].filter(s => s && !/^data:/i.test(String(s))).join(' '));
                    if (meta.trim()) found('logo/image keyword', kwFindLoose(meta, rules));
                }
            } catch (e) {}
        }

        // 3) inline SVG logos (title, aria-label, id, class, text)
        if (!hit) {
            try {
                const svgs = document.querySelectorAll('svg');
                const maxSvg = Math.min(svgs.length, 150);
                for (let i = 0; i < maxSvg && !hit; i++) {
                    const s = svgs[i];
                    const t = s.querySelector('title');
                    const txt = Array.prototype.slice.call(s.querySelectorAll('text, tspan')).map(x => x.textContent).join(' ');
                    const useHref = Array.prototype.slice.call(s.querySelectorAll('use')).map(u => u.getAttribute('href') || u.getAttribute('xlink:href') || '').join(' ');
                    const meta = low([
                        s.getAttribute('aria-label'), s.getAttribute('id'), s.getAttribute('class'),
                        t ? t.textContent : '', txt, useHref
                    ].filter(Boolean).join(' '));
                    if (meta.trim()) found('logo/svg keyword', kwFindLoose(meta, rules));
                }
            } catch (e) {}
        }

        // 4) CSS background logos
        if (!hit) {
            try {
                const els = document.querySelectorAll('header *, [class*="logo" i], [id*="logo" i], [class*="brand" i], [class*="banner" i]');
                const maxEl = Math.min(els.length, VISUAL_BG_SCAN_MAX);
                for (let i = 0; i < maxEl && !hit; i++) {
                    const bg = getComputedStyle(els[i]).backgroundImage;
                    if (!bg || bg === 'none' || bg.indexOf('url(') < 0 || /url\(\s*["']?data:/i.test(bg)) continue;
                    found('logo/background keyword', kwFindLoose(low(bg), rules));
                }
            } catch (e) {}
        }

        // 5) visible text (header / body)
        if (!hit) found('page header/text keyword', kwFindWord(topPageText(VISUAL_TEXT_SCAN_MAX), rules));

        visualCache = { href: location.href, ts: now, hit: hit };
        return hit;
    }

    /* ===== LOGO FINGERPRINT (dHash) ===== */
    function logoHashFromBitmap(src, w, h) {
        if (!w || !h || w < 16 || h < 8) return null;
        const c1 = document.createElement('canvas');
        c1.width = LOGO_W * 4; c1.height = LOGO_H * 4;
        const x1 = c1.getContext('2d', { willReadFrequently: true });
        x1.fillStyle = '#fff'; x1.fillRect(0, 0, c1.width, c1.height);
        x1.imageSmoothingQuality = 'high';
        x1.drawImage(src, 0, 0, w, h, 0, 0, c1.width, c1.height);       // throws if tainted
        const c2 = document.createElement('canvas');
        c2.width = LOGO_W; c2.height = LOGO_H;
        const x2 = c2.getContext('2d', { willReadFrequently: true });
        x2.imageSmoothingQuality = 'high';
        x2.drawImage(c1, 0, 0, c1.width, c1.height, 0, 0, LOGO_W, LOGO_H);
        const d = x2.getImageData(0, 0, LOGO_W, LOGO_H).data;           // throws if tainted
        const g = [];
        let mn = 255, mx = 0;
        for (let i = 0; i < d.length; i += 4) {
            const v = 0.299 * d[i] + 0.587 * d[i + 1] + 0.114 * d[i + 2];
            g.push(v);
            if (v < mn) mn = v;
            if (v > mx) mx = v;
        }
        if (mx - mn < 20) return null;                                  // blank / flat image
        let bits = '';
        for (let y = 0; y < LOGO_H; y++)
            for (let x = 0; x < LOGO_W - 1; x++)
                bits += g[y * LOGO_W + x] > g[y * LOGO_W + x + 1] ? '1' : '0';
        let hex = '';
        for (let i = 0; i < bits.length; i += 4) hex += parseInt(bits.slice(i, i + 4), 2).toString(16);
        return hex;
    }
    function logoDist(a, b) {
        let d = 0;
        for (let i = 0; i < a.length && i < b.length; i++) d += POP4[parseInt(a[i], 16) ^ parseInt(b[i], 16)];
        return d;
    }
    function logoMatch(h, rules) {
        for (const L of (rules.logos || [])) {
            if (L && L.h && L.h.length === h.length && logoDist(L.h, h) <= LOGO_MAXDIST) return L;
        }
        return null;
    }
    let logoFetches = 0;
    function logoCompute(c, cb) {
        let done = false;
        const fin = (h) => { if (done) return; done = true; cb(h); };
        if (c.el) {
            try { fin(logoHashFromBitmap(c.el, c.el.naturalWidth, c.el.naturalHeight)); return; } catch (e) {}
        }
        if (!c.url || !/^https?:/i.test(c.url) || typeof GM_xmlhttpRequest !== 'function' || logoFetches >= LOGO_FETCH_MAX) { fin(null); return; }
        logoFetches++;
        GM_xmlhttpRequest({
            method: 'GET', url: c.url, responseType: 'blob', anonymous: true, timeout: 15000,
            onload: (r) => {
                const b = r.response;
                if (r.status !== 200 || !b || b.size > 3e6) { fin(null); return; }
                const viaImg = () => {
                    const u = URL.createObjectURL(b);
                    const im = new Image();
                    im.onload = () => {
                        let h = null;
                        try { h = logoHashFromBitmap(im, im.naturalWidth || 64, im.naturalHeight || 64); } catch (e) {}
                        URL.revokeObjectURL(u); fin(h);
                    };
                    im.onerror = () => { URL.revokeObjectURL(u); fin(null); };
                    im.src = u;
                };
                if (typeof createImageBitmap === 'function') {
                    createImageBitmap(b).then(bm => {
                        let h = null;
                        try { h = logoHashFromBitmap(bm, bm.width, bm.height); } catch (e) {}
                        fin(h);
                    }).catch(viaImg);
                } else viaImg();
            },
            onerror: () => fin(null), ontimeout: () => fin(null)
        });
    }
    function logoCandidates() {
        const out = [], seen = new Set();
        const add = (key, url, el) => { if (!key || seen.has(key)) return; seen.add(key); out.push({ key: key, url: url, el: el }); };
        try {
            const imgs = document.querySelectorAll('img');
            for (let i = 0; i < imgs.length && i < LOGO_IMG_MAX; i++) {
                const img = imgs[i];
                if (!img.complete || img.naturalWidth < 24 || img.naturalHeight < 12 || img.naturalWidth > 1600) continue;
                const src = img.currentSrc || img.src;
                if (!src) continue;
                add(src.length > 300 ? 'h:' + hashStr(src) : src, src, img);
            }
        } catch (e) {}
        try {
            const els = document.querySelectorAll('header *, [class*="logo" i], [id*="logo" i], [class*="brand" i], [class*="banner" i]');
            for (let i = 0; i < els.length && i < VISUAL_BG_SCAN_MAX; i++) {
                const bg = getComputedStyle(els[i]).backgroundImage;
                const m = bg && bg.match(/url\(["']?([^"')]+)["']?\)/);
                if (m && /^https?:/i.test(m[1])) add('bg:' + m[1], m[1], null);
            }
        } catch (e) {}
        return out;
    }

    const logoCache = new Map();
    let logoHit = null, logoPending = 0, logoHref = '';
    function logoScanTick() {
        if (!gateOpen || !document.body) return;
        if (logoHref !== location.href) { logoHref = location.href; logoFetches = 0; }
        const rules = adminRules();
        if (!rules.logos.length || isRouterDomain || hostIs('lootwalls.com')) { logoHit = null; return; }
        let hit = null, started = 0;
        for (const c of logoCandidates()) {
            const e = logoCache.get(c.key);
            if (e === undefined) {
                if (started >= 3 || logoPending >= 4) continue;
                started++; logoPending++;
                logoCache.set(c.key, 'p');
                logoCompute(c, (h) => {
                    logoPending--;
                    logoCache.set(c.key, { h: h });
                    if (logoCache.size > 300) logoCache.delete(logoCache.keys().next().value);
                });
            } else if (e !== 'p' && e.h && !hit) {
                const L = logoMatch(e.h, rules);
                if (L) hit = { type: 'logo image', rule: L.n, msg: rules.msg };
            }
        }
        logoHit = hit;
    }

    function adminAddLogo() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        if (!document.body) { alert('Page is not ready yet.'); return; }
        const cands = logoCandidates().slice(0, 24);
        if (!cands.length) { alert('No logo-sized image found on this page.'); return; }
        closePanel();
        panelHost = document.createElement('div');
        panelHost.style.cssText = 'all:initial;';
        const root = panelHost.attachShadow({ mode: 'closed' });
        const wrap = mk('div', 'position:fixed;top:0;left:0;width:100%;height:100%;background:rgba(0,0,0,.75);z-index:2147483647;display:flex;align-items:center;justify-content:center;font-family:sans-serif;padding:12px;box-sizing:border-box;');
        const card = mk('div', 'background:#fff;color:#111;padding:16px;border-radius:12px;max-width:720px;width:100%;box-sizing:border-box;max-height:92vh;overflow:auto;');
        card.appendChild(mk('h3', 'margin:0 0 10px;font-size:17px;color:#111;', '🖼️ Click the logo you want to block'));
        const grid = mk('div', 'display:flex;flex-wrap:wrap;gap:10px;margin-bottom:12px;');
        cands.forEach(c => {
            const b = mk('button', 'border:2px solid #ccc;background:#eee;border-radius:8px;padding:8px;cursor:pointer;');
            const im = document.createElement('img');
            im.src = c.url;
            im.style.cssText = 'max-width:140px;max-height:70px;display:block;';
            b.appendChild(im);
            b.onclick = () => { closePanel(); pickLogo(c); };
            grid.appendChild(b);
        });
        card.appendChild(grid);
        const cl = mk('button', 'background:#333;color:#fff;border:none;padding:8px 14px;border-radius:6px;font-weight:bold;cursor:pointer;', 'Close');
        cl.onclick = closePanel;
        card.appendChild(cl);
        wrap.appendChild(card);
        root.appendChild(wrap);
        document.documentElement.appendChild(panelHost);
    }
    function pickLogo(c) {
        logoFetches = 0;
        logoCompute(c, (h) => {
            if (!h) { alert('Could not read this image (blank, transparent, or download blocked).\nTry another image.'); return; }
            const n = (prompt('Name for this logo (example: gfk):', '') || '').replace(/[\u0000-\u001f]/g, ' ').trim().toLowerCase().slice(0, 40);
            if (!n) return;
            if (!confirm('BLOCK every page that shows this logo?\nName: ' + n + '\nAll users get it within ~5-10 minutes.')) return;
            publishChange(cur => {
                cur.logos = Array.isArray(cur.logos) ? cur.logos : [];
                if (cur.logos.some(x => x && x.h && x.h.length === h.length && logoDist(x.h, h) <= 8)) { alert('This logo is already in the list.'); return false; }
                if (cur.logos.length >= 200) { alert('Logo list is full (max 200).'); return false; }
                cur.logos.push({ n: n, h: h });
            });
        });
    }

    /* v16.63: INSTANT BLOCK - re-check at once when the page changes (new / changed text, links, iframes, images) or the address changes */
    let instTimer = 0, instLast = 0, instInstalled = false;
    function instantCheck() {
        if (instTimer) return;
        const wait = Math.max(0, INSTANT_GAP_MS - (Date.now() - instLast));
        instTimer = setTimeout(() => {
            instTimer = 0; instLast = Date.now();
            try { visualCache.ts = 0; } catch (e) {}
            try { adminCheck(); } catch (e) {}
        }, wait);
    }
    function installInstantTriggers() {
        if (instInstalled) return;
        instInstalled = true;
        try {
            const mo = new MutationObserver(instantCheck);
            mo.observe(document, {
                childList: true, subtree: true, characterData: true, attributes: true,
                attributeFilter: ['src', 'href', 'action', 'srcset', 'alt', 'title', 'data-href', 'data-url', 'data-link', 'data-redirect', 'data-target-url', 'data-src-url']
            });
        } catch (e) {}
        let lastHref = location.href;
        noteHref();
        setInterval(() => { if (location.href !== lastHref) { lastHref = location.href; noteHref(); instantCheck(); } }, 100);
        try { if (window.navigation && window.navigation.addEventListener) window.navigation.addEventListener('currententrychange', () => { noteHref(); instantCheck(); }); } catch (e) {}
        ['popstate', 'hashchange', 'pageshow', 'load', 'DOMContentLoaded', 'readystatechange'].forEach(t => {
            try { (t === 'readystatechange' ? document : window).addEventListener(t, () => { noteHref(); instantCheck(); }, true); } catch (e) {}
        });
    }

    /* v16.66: NAVIGATION GUARD - installed synchronously at document-start (does not wait for the tab data). (see CHANGELOG.txt) */
    let navGuardOn = false;
    function gateNow() { try { return gateOpen || licenseStatus() === 'active'; } catch (e) { return false; } }
    function isLootUrl(u) { try { const h = new URL(u).hostname.toLowerCase(); return h === 'lootwalls.com' || h.endsWith('.lootwalls.com'); } catch (e) { return false; } }
    /* v16.73: a redirect / link / meta refresh going TO lootwalls.com used to be let through without any check. (see CHANGELOG.txt) */
    const LOOT_BOUND_STRICT = true;
    function lootBoundHit(u) {
        try {
            const x = new URL(u);
            if (!x.search && !x.hash) return null;
            return matchAdmin('https://loot-check.invalid/' + x.search + x.hash);
        } catch (e) { return null; }
    }
    function blockNavTarget(u, ev, why) {
        let hit = matchAdmin(u);
        if (isLootUrl(u)) {
            if (!LOOT_BOUND_STRICT || hostIs('lootwalls.com')) return false;
            hit = lootBoundHit(u);
        }
        if (!hit) return false;
        if (ev && ev.cancelable) { try { ev.preventDefault(); } catch (e) {} }
        if (hostIs('lootwalls.com')) { notify('🚫 Link blocked by admin', 'Matched ' + hit.type + ': ' + hit.rule, 'negative'); return true; }
        applyAdminBlock({ type: why + ' (' + hit.type + ')', rule: hit.rule, msg: hit.msg }, false);
        return true;
    }
    /* v16.67: fresh synchronous scan (caches bypassed) - used at the exact moment a redirect / submit / click happens */
    function freshAdminScan() {
        try { visualCache = { href: '', ts: 0, hit: null }; } catch (e) {}
        try { rootsCache = { ts: 0, v: null }; } catch (e) {}
        try { return matchAdminAny(); } catch (e) { return null; }
    }
    function navGuardSkip() { return hostIs('lootwalls.com') || hostInList(host, NON_SURVEY_HOSTS) || routerExempt(); }
    function lockCancel(ev) {
        try { if (ev.cancelable) ev.preventDefault(); } catch (e) {}
        try { ev.stopImmediatePropagation(); } catch (e) {}
    }
    /* returns true when the event was cancelled */
    function guardEvent(ev, why) {
        try {
            if (!gateNow() || navGuardSkip()) return false;
            if (adminBlocked) { lockCancel(ev); return true; }   // blocked page: nothing may leave / submit / continue
            const hit = freshAdminScan();
            if (hit) { lockCancel(ev); applyAdminBlock({ type: why + ' (' + hit.type + ')', rule: hit.rule, msg: hit.msg }, false); return true; }
        } catch (e) {}
        return false;
    }
    function installNavGuard() {
        if (navGuardOn) return;
        navGuardOn = true;
        try {
            if (window.navigation && window.navigation.addEventListener) window.navigation.addEventListener('navigate', (e) => {
                try {
                    if (!gateNow()) return;
                    const d = e.destination;
                    const u = d && d.url;
                    if (!u || d.sameDocument || !/^https?:/i.test(u)) return;   // about:blank (Exit button) stays allowed
                    if (routerExempt()) return;
                    if (navGuardSkip()) { blockNavTarget(u, e, 'redirect to a blocked link'); return; }
                    if (e.navigationType === 'reload' || e.navigationType === 'traverse') { if (!adminBlocked) freshAdminScan(); return; }
                    if (adminBlocked) { if (e.cancelable) e.preventDefault(); return; }       // v16.67: blocked page can NOT redirect anywhere (Lootwalls included)
                    if (blockNavTarget(u, e, 'redirect to a blocked link')) return;
                    const hit = freshAdminScan();                                              // v16.67: the page itself holds a blocked word / link right now
                    if (hit) {
                        if (e.cancelable) { try { e.preventDefault(); } catch (e2) {} }
                        applyAdminBlock({ type: 'redirect while page has a blocked item (' + hit.type + ')', rule: hit.rule, msg: hit.msg }, false);
                    }
                } catch (e3) {}
            });
        } catch (e) {}
        try {
            document.addEventListener('submit', (ev) => {
                try {
                    if (!gateNow()) return;
                    if (routerExempt()) return;
                    if (guardEvent(ev, 'form submit')) return;
                    const f = ev.target;
                    if (!f || !f.getAttribute) return;
                    const sub = ev.submitter;
                    const a = (sub && sub.getAttribute && sub.getAttribute('formaction')) || f.getAttribute('action');
                    if (!a) return;
                    const u = new URL(a, location.href).href;
                    if (/^https?:/i.test(u) && blockNavTarget(u, ev, 'form sent to a blocked link')) ev.stopImmediatePropagation();
                } catch (e) {}
            }, true);
        } catch (e) {}
        /* v16.67: the moment a Submit / Next / Continue button is pressed (before the site sends anything) the page is scanned again */
        try {
            const clickGuard = (ev) => {
                try {
                    if (!gateNow() || navGuardSkip()) return;
                    if (adminBlocked) { if (ev.target === adminHostEl) return; lockCancel(ev); return; }
                    const t = ev.target && ev.target.closest ? ev.target.closest('button, input[type=submit], input[type=button], input[type=image], [role=button], a[href]') : null;
                    if (!t) return;
                    guardEvent(ev, 'button pressed');
                } catch (e) {}
            };
            ['pointerdown', 'mousedown', 'click', 'auxclick', 'touchstart'].forEach(t => document.addEventListener(t, clickGuard, true));
            document.addEventListener('keydown', (ev) => {
                try { if (ev.key === 'Enter' || ev.key === ' ') { if (adminBlocked && gateNow() && !navGuardSkip()) lockCancel(ev); else if (ev.key === 'Enter') guardEvent(ev, 'Enter pressed'); } } catch (e) {}
            }, true);
        } catch (e) {}
        /* v16.67: fallback for browsers without the Navigation API (Firefox / Safari): ask the browser to stop the page from leaving */
        try {
            if (!(window.navigation && window.navigation.addEventListener)) {
                window.addEventListener('beforeunload', (ev) => {
                    try {
                        if (!gateNow() || navGuardSkip()) return;
                        if (adminBlocked || freshAdminScan()) { ev.preventDefault(); ev.returnValue = ''; }
                    } catch (e) {}
                }, true);
            }
        } catch (e) {}
    }
    /* <meta http-equiv="refresh" content="0;url=..."> redirect target */
    function metaRefreshHit(rules) {
        try {
            const ms = document.querySelectorAll('meta[http-equiv]');
            for (const m of ms) {
                if (String(m.getAttribute('http-equiv')).toLowerCase() !== 'refresh') continue;
                const mm = /url\s*=\s*['"]?([^'";]+)/i.exec(m.getAttribute('content') || '');
                if (!mm) continue;
                const u = new URL(mm[1].trim(), location.href).href;
                if (!/^https?:/i.test(u)) continue;
                const hit = isLootUrl(u) ? (LOOT_BOUND_STRICT ? lootBoundHit(u) : null) : matchAdmin(u, rules);   // v16.73
                if (hit) return { type: 'meta refresh to a blocked link (' + hit.type + ')', rule: hit.rule, msg: hit.msg };
            }
        } catch (e) {}
        return null;
    }

    let clickBlockInstalled = false;
    function installLinkClickBlock() {
        if (clickBlockInstalled) return;
        clickBlockInstalled = true;
        const handler = (ev) => {
            if (!gateOpen || routerExempt()) return;
            try {
                const path = ev.composedPath ? ev.composedPath() : [ev.target];
                let a = null;
                for (const el of path) {
                    if (el && el.tagName && String(el.tagName).toUpperCase() === 'A' && typeof el.href === 'string' && el.href) { a = el; break; }
                }
                if (!a || !/^https?:/i.test(a.href)) return;
                const hit = matchAdmin(a.href);
                if (!hit) return;
                ev.preventDefault();
                ev.stopImmediatePropagation();
                notify('🚫 Link blocked by admin', 'Matched ' + hit.type + ': ' + hit.rule, 'negative');
            } catch (e) {}
        };
        ['click', 'auxclick'].forEach(t => document.addEventListener(t, handler, true));
    }

    /* v16.63: every address this page has had (pushState / replaceState / hash changes) is remembered */
    const SEEN_HREFS = [];
    function noteHref() {
        try {
            const h = location.href;
            if (h && !SEEN_HREFS.includes(h)) { SEEN_HREFS.push(h); if (SEEN_HREFS.length > 40) SEEN_HREFS.shift(); }
        } catch (e) {}
    }
    let rootsCache = { ts: 0, v: null };
    function rootsFast() {
        const n = Date.now();
        if (!rootsCache.v || n - rootsCache.ts > 600) rootsCache = { ts: n, v: collectRoots() };
        return rootsCache.v;
    }
    /* v16.71: RESOURCE HOST SCAN. A userscript can NOT see the middle hops of a server redirect (301/302), only the page that (see CHANGELOG.txt) */
    const RESOURCE_HOST_SCAN = true;
    let resIdx = 0, resRules = null, resHit = null;
    function scanResourceHosts(rules) {
        if (!RESOURCE_HOST_SCAN || isRouterDomain || hostIs('lootwalls.com') || taintExempt()) return null;
        try {
            if (resRules !== rules) { resRules = rules; resIdx = 0; resHit = null; }
            if (resHit) return resHit;
            if (!rules.domains || !rules.domains.length || !window.performance || !performance.getEntriesByType) return null;
            const list = performance.getEntriesByType('resource');
            if (resIdx > list.length) resIdx = 0;   // the browser trimmed its buffer
            const seenHosts = new Set();
            for (; resIdx < list.length && resIdx < 800; resIdx++) {
                const nm = list[resIdx].name;
                if (!nm || !/^https?:/i.test(nm)) continue;
                let h = '';
                try { h = new URL(nm).hostname.toLowerCase().replace(/^www\./, ''); } catch (e) { continue; }
                if (!h || h === host || seenHosts.has(h) || hostInList(h, NON_SURVEY_HOSTS)) continue;
                seenHosts.add(h);
                const d = rules.domains.find(x0 => {
                    const x = String(x0 || '').toLowerCase().replace(/^https?:\/\//, '').replace(/^www\./, '').replace(/\/+$/, '');
                    if (!x || x.indexOf('/') >= 0) return false;   // host rules only (path rules cannot be judged from a host)
                    return h === x || h.endsWith('.' + x);
                });
                if (d) { resHit = { type: 'page loads files from a blocked domain', rule: d, msg: rules.msg }; return resHit; }
            }
        } catch (e) {}
        return null;
    }
    function matchAdminAny() {
        if (routerExempt()) return null;   // v16.76
        noteHref();
        const rules = adminRules();
        if (urlAllowed(location.href, rules)) return null;   // v16.23: allowed page ignores the whole blocklist (links, iframes, title, logos)
        let hit = matchAdmin(location.href, rules);
        if (hit) return hit;
        /* v16.62: the address the page was loaded with (same site only), in case the site shortened the live address afterwards */
        for (const u0 of [NAV_HREF, FIRST_HREF].concat(SEEN_HREFS)) {
            try {
                if (!u0 || u0 === location.href || !/^https?:/i.test(u0)) continue;
                if (new URL(u0).hostname.toLowerCase() !== location.hostname.toLowerCase()) continue;
                hit = matchAdmin(u0, rules);
                if (hit) return { type: hit.type + ' (address the page was opened with)', rule: hit.rule, msg: hit.msg };
            } catch (e) {}
        }
        /* v16.64: the page we came from (a blocked site / survey link that redirected here). Not used on router / Lootwalls pages. */
        try {
            const ref = document.referrer;
            if (ref && /^https?:/i.test(ref) && !taintExempt()) {
                hit = matchAdmin(ref, rules);
                if (hit) return { type: hit.type + ' (referrer)', rule: hit.rule, msg: hit.msg };
            }
        } catch (e) {}
        if (!hostIs('lootwalls.com') && document.documentElement) {
            hit = metaRefreshHit(rules);
            if (hit) return hit;
        }
        try {
            const sizeRuleOn = (isRouterDomain || hostIs('lootwalls.com'));
            const frames = document.querySelectorAll('iframe[src]');
            for (const f of frames) {
                if (!/^https?:/i.test(f.src)) continue;
                if (sizeRuleOn) {   // v16.63: on normal pages an iframe of ANY size counts; routers keep the size rule
                    const r = f.getBoundingClientRect();
                    if (r.width < IFRAME_MIN_W || r.height < IFRAME_MIN_H) continue;
                }
                hit = matchAdmin(f.src, rules);
                if (hit) return hit;
            }
        } catch (e) {}
        if (linkPageBlockAllowed() && document.body) {
            try { hit = scanLinksIn(rootsFast()); } catch (e) { hit = null; }   // v16.63: deep scan on EVERY check (was every 5th)
            if (hit) return hit;
        }
        hit = scanResourceHosts(rules);   // v16.71
        if (hit) return hit;
        if (document.body) {
            hit = scanHostKeywords(rules);
            if (hit) return hit;
            hit = scanVisualKeywords(rules);
            if (hit) return hit;
        }
        if (logoHit) return logoHit;
        return null;
    }
    function removeAdminBlock() {
        adminBlocked = false; adminHit = null;
        if (adminHostEl) { try { adminHostEl.remove(); } catch (e) {} adminHostEl = null; }
        try { document.documentElement.style.removeProperty('overflow'); if (document.body) document.body.style.removeProperty('overflow'); } catch (e) {}
        scheduleScan(300);
    }
    /* v16.11: after window.stop() the page can have NO <html> element at all; create one so the red screen can still be shown */
    function ensureRoot() {
        if (document.documentElement) return true;
        try { document.appendChild(document.createElement('html')); } catch (e) {}
        return !!document.documentElement;
    }

    /* v16.12: replace the WHOLE page with our own block page (document.write). (see CHANGELOG.txt) */

    /* v16.68: while blocked - no scrolling behind the red screen, tab title locked, red screen re-attached at once if the site removes it */
    let blockLockOn = false;
    function lockBlockedPage() {
        try {
            document.documentElement.style.setProperty('overflow', 'hidden', 'important');
            if (document.body) document.body.style.setProperty('overflow', 'hidden', 'important');
        } catch (e) {}
        if (blockLockOn) return;
        blockLockOn = true;
        try {
            const mo = new MutationObserver(() => {
                try {
                    if (!adminBlocked) return;
                    if (!adminHostEl || !adminHostEl.isConnected) renderAdminBlock();
                    if (document.title !== '\uD83D\uDEAB Blocked by admin') document.title = '\uD83D\uDEAB Blocked by admin';
                    if (document.body && document.body.style.overflow !== 'hidden') document.body.style.setProperty('overflow', 'hidden', 'important');
                } catch (e) {}
            });
            mo.observe(document, { childList: true, subtree: true, characterData: true });
        } catch (e) {}
    }
    /* v16.68: local history of blocked pages (host + path + rule only, no query string) */
    const BLOCK_HIST_KEY = 'argon_v16_block_history';
    function logBlockHistory(hit) {
        try {
            const cur = gGet(BLOCK_HIST_KEY, []);
            const arr = Array.isArray(cur) ? cur : [];
            const rule = String(hit.rule || '').slice(0, 80), type = String(hit.type || '').slice(0, 80), now = Date.now();
            if (arr[0] && arr[0].host === host && arr[0].rule === rule && now - arr[0].ts < 60000) return;
            arr.unshift({ ts: now, host: host, path: String(location.pathname || '').slice(0, 80), type: type, rule: rule });
            gSet(BLOCK_HIST_KEY, arr.slice(0, 50));
        } catch (e) {}
    }
    function showBlockHistory() {
        const arr = gGet(BLOCK_HIST_KEY, []);
        if (!Array.isArray(arr) || !arr.length) { alert('No blocked survey recorded yet.'); return; }
        alert('Last blocked pages (' + arr.length + ' saved):\n\n' + arr.slice(0, 25).map(r => fmtDT(r.ts) + '  ' + r.host + r.path + '\n    ' + r.type + ': ' + r.rule).join('\n'));
    }

    function renderAdminBlock() {
        if (!adminBlocked) return;
        if (adminHostEl && adminHostEl.isConnected) return;
        /* fallback: old shadow-DOM overlay */
        if (!ensureRoot()) { setTimeout(renderAdminBlock, 200); return; }
        try { document.title = '🚫 Blocked by admin'; } catch (e) {}
        adminHostEl = document.createElement('div');
        adminHostEl.style.cssText = 'all:initial;';
        const root = adminHostEl.attachShadow({ mode: 'closed' });
        const wrap = mk('div', 'position:fixed;top:0;left:0;width:100%;height:100%;background:#5c0a12;z-index:2147483647;display:flex;align-items:center;justify-content:center;font-family:sans-serif;color:#fff;text-align:center;padding:20px;box-sizing:border-box;');
        const card = mk('div', 'background:rgba(0,0,0,0.55);padding:28px;border-radius:12px;max-width:560px;width:100%;border:2px solid #ff4d4d;');
        card.appendChild(mk('h2', 'margin:0 0 12px;color:#ffeb3b;font-size:20px;line-height:1.3;', '🚫 This survey is BLOCKED by admin'));
        card.appendChild(mk('p', 'font-size:15px;line-height:1.5;margin:0 0 10px;',
            (adminHit && adminHit.msg) ? adminHit.msg : 'This survey / router is on the prohibited list. Do not take it.'));
        if (adminHit) card.appendChild(mk('div', 'font-size:12px;opacity:.8;margin:8px 0 14px;word-break:break-all;', 'Matched ' + adminHit.type + ': ' + adminHit.rule));
        try {
            const shown = String(adminHref || location.href).replace(/[?#].*$/, '');
            card.appendChild(mk('div', 'font:12px monospace;opacity:.75;margin:0 0 12px;word-break:break-all;background:rgba(0,0,0,.35);padding:8px;border-radius:6px;', shown));
        } catch (e) {}
        const cp = mk('button', 'background:transparent;color:#fff;border:1px solid #fff;padding:12px 18px;border-radius:6px;cursor:pointer;font-size:14px;margin-right:8px;', '\uD83D\uDCCB Copy link');
        cp.onclick = () => {
            try { navigator.clipboard.writeText(adminHref || location.href).then(() => { cp.textContent = '\u2705 Copied'; setTimeout(() => { cp.textContent = '\uD83D\uDCCB Copy link'; }, 1800); }); } catch (e) {}
        };
        card.appendChild(cp);
        const btn = mk('button', 'background:#ffeb3b;color:#000;border:none;padding:12px 26px;border-radius:6px;font-weight:bold;cursor:pointer;font-size:15px;', 'Exit');
        btn.onclick = () => {
            try { window.close(); } catch (e) {}
            setTimeout(() => { try { location.replace('about:blank'); } catch (e) {} }, 200);
        };
        card.appendChild(btn);
        wrap.appendChild(card);
        root.appendChild(wrap);
        document.documentElement.appendChild(adminHostEl);
        lockBlockedPage();
    }
    /* v16.64: REDIRECT CHAIN MEMORY. When a page is blocked, the tab remembers it for TAINT_MS; (see CHANGELOG.txt) */
    const TAINT_MS = 15000;
    let taintDone = false, tabReady = false, pendingTaint = null;
    /* v16.66: Router pages are NOT exempt any more (that was why a redirect through a router only gave an alert). Only Lootwalls is exempt. */
    function taintExempt() { return hostIs('lootwalls.com') || hostInList(host, NON_SURVEY_HOSTS) || routerExempt(); }
    function taintMark(hit) {
        try {
            if (!hit || taintExempt()) return;
            const o = { ts: Date.now(), type: String(hit.type || ''), rule: String(hit.rule || '') };
            if (!tabReady) pendingTaint = o;          // tab data not loaded yet: saving now would overwrite it
            else tabSet('taint', o);
        } catch (e) {}
    }
    function taintHit() {
        try {
            if (taintExempt()) return null;
            const t = tabGet('taint');
            if (!t || !t.ts || Date.now() - t.ts > TAINT_MS) return null;
            if (urlAllowed(location.href)) return null;
            return { type: 'redirected from a blocked link (' + t.type + ')', rule: t.rule, msg: adminRules().msg };
        } catch (e) { return null; }
    }
    function adminCheck() {
        if (!gateOpen) return;
        if (routerExempt()) return;   // v16.76
        if (adminBlocked) {
            /* v16.63: fully STICKY. Once blocked, the block stays (even if the word / link disappears a moment later or the address ch (see CHANGELOG.txt) */
            if (location.href !== adminHref) adminHref = location.href;
            if (adminRules().v > adminBlockVer && !matchAdminAny()) { removeAdminBlock(); return; }
            if (!adminHostEl || !adminHostEl.isConnected) renderAdminBlock();
            return;
        }
        if (!taintDone) { taintDone = true; const th = taintHit(); if (th) { applyAdminBlock(th, true); return; } }
        const hit = matchAdminAny();
        if (!hit) return;
        applyAdminBlock(hit, false);
    }
    function applyAdminBlock(hit, noTaint) {
        if (adminBlocked) return;
        adminBlocked = true;
        adminHit = hit;
        adminHref = location.href;
        adminBlockVer = adminRules().v;
        logBlockHistory(hit);
        /* v16.13: no window.stop() / document.write: they left a blank page. Cover the page with the overlay instead. */
        if (blockActive) clearBlock();
        renderAdminBlock();
        if (!adminRetryOn) {
            adminRetryOn = true;
            (function retryRender() {                       // v16.11: DOMContentLoaded never fires after window.stop()
                if (!adminBlocked) { adminRetryOn = false; return; }
                if (!adminHostEl || !adminHostEl.isConnected) renderAdminBlock();
                setTimeout(retryRender, 400);
            })();
        }
        if (!noTaint) taintMark(hit);
        notify('🚫 Blocked by admin', 'Matched ' + hit.type + ': ' + hit.rule, 'negative');
    }

    /* ---------- RED SCREEN of a BLOCKED Access ID ---------- */
    function removeLicenseBlock() {
        if (licHostEl) { try { licHostEl.remove(); } catch (e) {} licHostEl = null; }
    }
    function renderLicenseBlock() {
        if (curStatus !== 'blocked' || BLOCKED_SCREEN !== 'all') return;
        if (!ensureRoot()) { setTimeout(renderLicenseBlock, 200); return; }   // v16.11
        if (licHostEl && licHostEl.isConnected) return;
        licHostEl = document.createElement('div');
        licHostEl.style.cssText = 'all:initial;';
        const root = licHostEl.attachShadow({ mode: 'closed' });
        const wrap = mk('div', 'position:fixed;top:0;left:0;width:100%;height:100%;background:#5c0a12;z-index:2147483647;display:flex;align-items:center;justify-content:center;font-family:sans-serif;color:#fff;text-align:center;padding:20px;box-sizing:border-box;');
        const card = mk('div', 'background:rgba(0,0,0,0.55);padding:28px;border-radius:12px;max-width:560px;width:100%;border:2px solid #ff4d4d;');
        card.appendChild(mk('h2', 'margin:0 0 12px;color:#ffeb3b;font-size:20px;line-height:1.3;', '⛔ Your Access ID is blocked by admin'));
        card.appendChild(mk('p', 'font-size:15px;line-height:1.5;margin:0 0 8px;', 'আপনার Access ID অ্যাডমিন ব্লক করেছে। এই এক্সটেনশনের কোনো ফিচার চলবে না।'));
        card.appendChild(mk('div', 'font:13px monospace;opacity:.9;margin:8px 0 14px;word-break:break-all;', (getEmpName() ? 'Name: ' + getEmpName() + '  |  ' : '') + 'Access ID: ' + getClientId()));
        const btn = mk('button', 'background:#ffeb3b;color:#000;border:none;padding:12px 26px;border-radius:6px;font-weight:bold;cursor:pointer;font-size:15px;', 'Close tab');
        btn.onclick = () => { try { window.close(); } catch (e) {} };
        card.appendChild(btn);
        wrap.appendChild(card);
        root.appendChild(wrap);
        document.documentElement.appendChild(licHostEl);
    }
    function stateNotify(st) {
        const last = Number(gGet(NOTIFY_KEY, 0)) || 0;
        const gap = st === 'blocked' ? 10 * MIN : 12 * HOUR;
        if (Date.now() - last < gap) return;
        gSet(NOTIFY_KEY, Date.now());
        if (st === 'blocked') notify('⛔ Argon: Access ID blocked', 'The admin blocked your Access ID ' + getClientId() + '. All features are off.', 'negative');
        else if (isExpiredId(getClientId())) notify('⏰ Argon: subscription expired', (getEmpName() ? getEmpName() + ' | ' : '') + 'Access ID ' + getClientId() + '. Contact the admin to renew. Features are off.');
        else notify('🟡 Argon: waiting for approval', (getEmpName() ? getEmpName() + ' | ' : '') + 'Access ID ' + getClientId() + '. Give it to the admin. Features start after approval.');
    }

    function applyGate() {
        const st = licenseStatus();
        curStatus = st;
        if (st === 'active') {
            gateOpen = true;
            removeLicenseBlock();
            startFeatures();
        } else {
            const wasOpen = gateOpen;
            gateOpen = false;
            if (wasOpen) {
                if (blockActive) clearBlock();
            }
            if (st === 'blocked') {
                if (BLOCKED_SCREEN === 'all') { renderLicenseBlock(); onReady(renderLicenseBlock); }
                else stateNotify(st);
            } else {
                removeLicenseBlock();
                stateNotify(st);
            }
        }
        registerMenu(false);
    }

    function refreshAdminList(force, cb) {
        if (typeof GM_xmlhttpRequest !== 'function' || !REMOTE_LIST_URL) { if (cb) cb('Remote list not available.'); return; }
        const cur = gGet(ADMIN_KEY, null);
        const now = Date.now();
        if (!force) {
            if (cur && now - (cur.fetchedAt || 0) < REMOTE_REFRESH_MS) return;
            if (now - Number(gGet(ADMIN_KEY + '_try', 0)) < 15000) return;
        }
        gSet(ADMIN_KEY + '_try', now);
        GM_xmlhttpRequest({
            method: 'GET',
            url: REMOTE_LIST_URL + (REMOTE_LIST_URL.includes('?') ? '&' : '?') + 't=' + now,
            anonymous: true, nocache: true, timeout: 15000, responseType: 'text',
            onload: (r) => {
                let msg = 'Download failed (HTTP ' + r.status + '). Old list kept.';
                if (r.status === 200 && String(r.responseText).length < 500000) {
                    let p = parseAdminList(r.responseText);
                    if (p && cur && Number(p.v) < Number(cur.v) && Date.now() - Number(cur.verAt || 0) < 20 * MIN) {
                        /* v16.24: GitHub's raw CDN can return an OLDER cached copy right after the admin published. (see CHANGELOG.txt) */
                        p = null;
                        msg = 'Older cached list ignored (local v' + cur.v + ' is newer). Try again in a few minutes.';
                    } else if (p) {
                        p.verAt = (cur && Number(p.v) === Number(cur.v) && cur.verAt) ? cur.verAt : Date.now();
                        const oldU = JSON.stringify((cur && cur.unlocks) || []);
                        gSet(ADMIN_KEY, p);
                        applyLockDays(p.lockDays);
                        visualCache = { href: '', ts: 0, hit: null };   // v16.2: drop stale visual cache after a list update
                        if (blockActive && JSON.stringify(p.unlocks || []) !== oldU) { clearBlock(); scheduleScan(300); }
                        msg = 'Admin list updated: v' + p.v + ', ' + p.domains.length + ' domains, ' + p.keywords.length + ' keywords, ' + p.logos.length + ' logos.';
                        applyGate();
                        adminCheck();
                        registerMenu(true);
                    } else if (!msg.startsWith('Older')) msg = 'Invalid list file. Old list kept.';
                }
                if (cb) cb(msg);
            },
            onerror: () => { if (cb) cb('Network error. Old list kept.'); },
            ontimeout: () => { if (cb) cb('Timeout. Old list kept.'); }
        });
    }

    /* =====================================================================
     * ADMIN LOGIN + PUBLISH
     * ===================================================================== */
    function sha256hex(str) {
        const msg = unescape(encodeURIComponent(str));
        const rr = (v, a) => (v >>> a) | (v << (32 - a));
        const K = [], H = [];
        let pc = 0;
        const isP = {};
        for (let c = 2; pc < 64; c++) {
            if (!isP[c]) {
                for (let i = 0; i < 313; i += c) isP[i] = c;
                if (pc < 8) H[pc] = (Math.pow(c, 1 / 2) * 4294967296) | 0;
                K[pc++] = (Math.pow(c, 1 / 3) * 4294967296) | 0;
            }
        }
        const bytes = [];
        for (let i = 0; i < msg.length; i++) bytes.push(msg.charCodeAt(i));
        const bitLen = bytes.length * 8;
        bytes.push(0x80);
        while (bytes.length % 64 !== 56) bytes.push(0);
        const hi = Math.floor(bitLen / 4294967296), lo = bitLen >>> 0;
        [hi, lo].forEach(x => { for (let s = 24; s >= 0; s -= 8) bytes.push((x >>> s) & 255); });
        for (let off = 0; off < bytes.length; off += 64) {
            const w = [];
            for (let i = 0; i < 16; i++) w[i] = (bytes[off + 4 * i] << 24) | (bytes[off + 4 * i + 1] << 16) | (bytes[off + 4 * i + 2] << 8) | (bytes[off + 4 * i + 3]);
            for (let i = 16; i < 64; i++) {
                const s0 = rr(w[i - 15], 7) ^ rr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
                const s1 = rr(w[i - 2], 17) ^ rr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
                w[i] = (w[i - 16] + s0 + w[i - 7] + s1) | 0;
            }
            let [a, b, c, d, e, f, g, h] = H;
            for (let i = 0; i < 64; i++) {
                const S1 = rr(e, 6) ^ rr(e, 11) ^ rr(e, 25);
                const ch = (e & f) ^ (~e & g);
                const t1 = (h + S1 + ch + K[i] + w[i]) | 0;
                const S0 = rr(a, 2) ^ rr(a, 13) ^ rr(a, 22);
                const maj = (a & b) ^ (a & c) ^ (b & c);
                const t2 = (S0 + maj) | 0;
                h = g; g = f; f = e; e = (d + t1) | 0; d = c; c = b; b = a; a = (t1 + t2) | 0;
            }
            const v = [a, b, c, d, e, f, g, h];
            for (let i = 0; i < 8; i++) H[i] = (H[i] + v[i]) | 0;
        }
        return H.map(x => ('00000000' + (x >>> 0).toString(16)).slice(-8)).join('');
    }

    function adminUnlocked() {
        const s = tabGet('adm');
        return !!(s && Date.now() - s.ts < ADMIN_SESSION_MS);
    }
    function adminLogin() {
        const f = gGet(ADMIN_FAIL_KEY, { n: 0, until: 0 });
        if (Date.now() < f.until) { alert('Too many wrong attempts. Try again later.'); return; }
        const p = prompt('Admin password:');
        if (p === null) return;
        if (sha256hex(ADMIN_SALT + p) === ADMIN_PASS_HASH) {
            gSet(ADMIN_FAIL_KEY, { n: 0, until: 0 });
            tabSet('adm', { ts: Date.now() });
            registerMenu(true);
            alert('Admin unlocked for ' + Math.round(ADMIN_SESSION_MS / MIN) + ' minutes (this tab).');
        } else {
            f.n++;
            if (f.n >= 5) { f.until = Date.now() + 10 * MIN; f.n = 0; }
            gSet(ADMIN_FAIL_KEY, f);
            alert('Wrong password.');
        }
    }
    function adminLogout() { tabSet('adm', undefined); closePanel(); registerMenu(true); }

    function ghApi(method, bodyObj, cb) {
        const token = gGet(TOKEN_KEY, '');
        if (!token) { cb(0, null, 'No GitHub token set. Use "ADMIN: Set GitHub token" first.'); return; }
        GM_xmlhttpRequest({
            method: method,
            url: 'https://api.github.com/repos/' + GH_OWNER + '/' + GH_REPO + '/contents/' + GH_PATH + (method === 'GET' ? '?ref=' + GH_BRANCH : ''),
            headers: {
                'Authorization': 'Bearer ' + token,
                'Accept': 'application/vnd.github+json',
                'Content-Type': 'application/json'
            },
            data: bodyObj ? JSON.stringify(bodyObj) : undefined,
            anonymous: true, nocache: true, timeout: 20000, responseType: 'text',
            onload: r => cb(r.status, r.responseText, ''),
            onerror: () => cb(0, null, 'Network error.'),
            ontimeout: () => cb(0, null, 'Timeout.')
        });
    }
    function publishChange(mutator, opts) {
        opts = opts || {};
        const end = (ok, msg) => {
            if (opts.onEnd) { try { opts.onEnd(ok, msg || ''); } catch (e) {} }
            else if (msg) alert(msg);
        };
        if (!adminUnlocked()) { end(false, 'Admin session expired. Login again.'); registerMenu(true); return; }
        ghApi('GET', null, (st, txt, err) => {
            if (err) { end(false, err); return; }
            if (st === 401 || st === 403) { end(false, 'GitHub refused the token (HTTP ' + st + '). Check token permission.'); return; }
            if (st === 404) { end(false, 'File ' + GH_PATH + ' not found in the repo. Create it first.'); return; }
            if (st !== 200) { end(false, 'GitHub error HTTP ' + st); return; }
            let cur, sha;
            try {
                const j = JSON.parse(txt);
                sha = j.sha;
                let raw = '';
                try { raw = decodeURIComponent(escape(atob(String(j.content || '').replace(/\s/g, '')))); } catch (e) { raw = ''; }
                raw = raw.replace(/^\uFEFF/, '').trim();
                try { cur = raw ? JSON.parse(raw) : null; } catch (e) { cur = null; }
                if (!cur || typeof cur !== 'object' || Array.isArray(cur)) {
                    if (!confirm('The list file on GitHub is empty or not valid JSON.\nReplace it with a fresh list and continue?')) { end(false, ''); return; }
                    cur = {};
                }
            } catch (e) { end(false, 'Could not read the GitHub response.'); return; }
            cur.domains = Array.isArray(cur.domains) ? cur.domains : [];
            cur.keywords = Array.isArray(cur.keywords) ? cur.keywords : [];
            const note = mutator(cur);
            if (note === false) { end(false, ''); return; }
            cur.version = (Number(cur.version) || 0) + 1;
            const content = btoa(unescape(encodeURIComponent(JSON.stringify(cur, null, 2))));
            ghApi('PUT', { message: 'admin update v' + cur.version, content: content, sha: sha, branch: GH_BRANCH }, (st2, txt2, err2) => {
                if (err2) { end(false, err2); return; }
                if (st2 === 200 || st2 === 201) {
                    const p = parseAdminList(JSON.stringify(cur));
                    if (p) { p.verAt = Date.now(); gSet(ADMIN_KEY, p); applyLockDays(p.lockDays); }
                    applyGate();
                    adminCheck();
                    registerMenu(true);
                    end(true, 'Published v' + cur.version + '. All users get it within ~5-10 minutes. Domains: ' + cur.domains.length + ', Keywords: ' + cur.keywords.length + ', Logos: ' + (Array.isArray(cur.logos) ? cur.logos.length : 0));
                } else end(false, 'Publish failed (HTTP ' + st2 + ').' + (st2 === 409 ? ' The list changed meanwhile, try again.' : ''));
            });
        });
    }
    function adminAddRule(kind) {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt(kind === 'd' ? 'Domain to block (example: badsurvey.com):' : 'Keyword to block (min 3 letters, part of URL, title or logo/header):');
        if (!raw) return;
        const v = cleanList([raw], kind)[0];
        if (!v) { alert('Invalid ' + (kind === 'd' ? 'domain' : 'keyword (min 3 chars)') + '.'); return; }
        if (kind === 'd' && hostInList(v, NON_SURVEY_HOSTS)) { alert('This domain is protected (never blocked).'); return; }
        publishChange(cur => {
            const arr = kind === 'd' ? cur.domains : cur.keywords;
            if (arr.includes(v)) { alert('Already in the list.'); return false; }
            arr.push(v);
        });
    }
    /* v17.10: add / remove SAME-TOPIC domains (one completed survey there = every new survey there is a REPEAT until the lock ends) */
    function askSameTopicDomains(title) {
        const raw = prompt(title);
        if (!raw) return [];
        const out = [], bad = [];
        raw.split(/[\s,]+/).filter(Boolean).forEach(t => {
            const d = cleanList([t.split(/[?#]/)[0]], 'd')[0];
            if (!d || hostInList(d, NON_SURVEY_HOSTS) || hostInList(d, ROUTER_DOMAINS)) bad.push(t);
            else if (!out.includes(d)) out.push(d);
        });
        if (bad.length) alert('Skipped (invalid, protected or router domain):\n' + bad.join('\n'));
        return out;
    }
    function adminAddSameTopic() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const doms = askSameTopicDomains('SAME-TOPIC domain(s) to add (paste link or domain).\nExample: https://ccfresearch.qualtrics.com\nAfter one completed survey there, every new survey on that domain is a REPEAT until the lock ends.');
        if (!doms.length) return;
        if (!confirm('Add as SAME-TOPIC for ALL users:\n\n' + doms.join('\n') + '\n\nContinue?')) return;
        publishChange(cur => {
            cur.sameTopic = Array.isArray(cur.sameTopic) ? cur.sameTopic : [];
            let added = 0;
            doms.forEach(d => { if (!cur.sameTopic.includes(d) && !SAME_TOPIC_HOSTS.includes(d)) { cur.sameTopic.push(d); added++; } });
            if (!added) { alert('Already in the list.'); return false; }
        });
    }
    function adminRemoveSameTopic() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const list = (gGet(ADMIN_KEY, null) || {}).sameTopic || [];
        const doms = askSameTopicDomains('SAME-TOPIC domain to REMOVE.\n\nAdded by admin:\n' + (list.join('\n') || '(none)') + '\n\nBuilt-in (cannot be removed here):\n' + SAME_TOPIC_HOSTS.join('\n'));
        if (!doms.length) return;
        publishChange(cur => {
            const old = Array.isArray(cur.sameTopic) ? cur.sameTopic : [];
            cur.sameTopic = old.filter(x => !doms.includes(noWww(x)));
            if (cur.sameTopic.length === old.length) { alert('Not found in the added list.'); return false; }
        });
    }
    /* v16.99: block a survey for EVERY user when this whole word appears in its link, domain or path */
    function adminAddWord() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('EXACT word to block for ALL users (min 3 letters).\nBlocked when this whole word is in the survey link, domain or path.\nExample: "lucid" blocks lucid.com and /lucid/ but NOT lucidhq.com');
        if (!raw) return;
        const v = cleanList([raw], 'k')[0];
        if (!v) { alert('Invalid word (3 to 100 characters).'); return; }
        if (/^(https?|www|com|net|org|html?|php|index|survey|user)$/.test(v)) { alert('"' + v + '" is too common and would block normal pages.'); return; }
        publishChange(cur => {
            cur.words = Array.isArray(cur.words) ? cur.words : [];
            if (cur.words.includes(v)) { alert('Already in the list.'); return false; }
            cur.words.push(v);
        });
    }
    function adminBlockSurvey() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('Paste the survey link(s) to BLOCK for every user (more than one: separate with space or new line):');
        if (!raw) return;
        const links = raw.split(/[\s,]+/).filter(x => /^https?:\/\//i.test(x));
        if (!links.length) { alert('No valid link found. The link must start with http:// or https://'); return; }
        const keys = [], doms = [], bad = [];
        links.forEach(l => {
            let u;
            try { u = new URL(l); } catch (e) { bad.push(l); return; }
            const h = u.hostname.toLowerCase().replace(/^www\./, '');
            if (hostInList(h, NON_SURVEY_HOSTS)) { bad.push(h + ' (protected site)'); return; }
            let k = projectKeyFromHref(l) || linkKeyFromUrl(l);
            if (!k) {
                const p = u.pathname.replace(/\/+$/, '').toLowerCase();
                if (p.length > 1) k = 'u::' + h + p;
            }
            if (k) { if (!keys.includes(k)) keys.push(k); }
            else if (!doms.includes(h)) doms.push(h);
        });
        if (bad.length) alert('Skipped:\n' + bad.join('\n'));
        if (!keys.length && !doms.length) return;
        let q = 'BLOCK for ALL users (they will see the red block screen):\n\n';
        if (keys.length) q += 'SURVEYS:\n' + keys.join('\n') + '\n\n';
        if (doms.length) q += 'NO survey ID found, so the WHOLE DOMAIN will be blocked:\n' + doms.join('\n') + '\n\n';
        q += 'Continue?';
        if (!confirm(q)) return;
        publishChange(cur => {
            cur.surveys = Array.isArray(cur.surveys) ? cur.surveys : [];
            let added = 0;
            keys.forEach(k => { if (!cur.surveys.includes(k)) { cur.surveys.push(k); added++; } });
            doms.forEach(d => { if (!cur.domains.includes(d)) { cur.domains.push(d); added++; } });
            if (cur.surveys.length > 2000) { alert('Survey list is full (max 2000).'); return false; }
            if (!added) { alert('Already blocked.'); return false; }
        });
    }
    function adminBlockPrefix() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('Paste the link PATH to block (every survey under it gets blocked).\nExample: https://lucid.qualtrics.com/jfe/form/');
        if (!raw) return;
        const keys = [], bad = [];
        raw.split(/[\s,]+/).filter(Boolean).forEach(l => {
            let hp;
            try {
                if (!/^https?:\/\//i.test(l)) { bad.push(l); return; }
                hp = hostPathOf(l);
                const h = new URL(l).hostname.toLowerCase();
                if (hostInList(h, NON_SURVEY_HOSTS)) { bad.push(h + ' (protected site)'); return; }
            } catch (e) { bad.push(l); return; }
            if (!hp.includes('/')) { bad.push(l + ' (no path, use "Add domain" for a whole domain)'); return; }
            const k = 'p::' + hp;
            if (!keys.includes(k)) keys.push(k);
        });
        if (bad.length) alert('Skipped:\n' + bad.join('\n'));
        if (!keys.length) return;
        if (!confirm('BLOCK every survey whose link starts with:\n\n' + keys.map(k => k.slice(3) + '/...').join('\n') + '\n\nAll users will see the red block screen. Continue?')) return;
        publishChange(cur => {
            cur.surveys = Array.isArray(cur.surveys) ? cur.surveys : [];
            let added = 0;
            keys.forEach(k => { if (!cur.surveys.includes(k)) { cur.surveys.push(k); added++; } });
            if (cur.surveys.length > 2000) { alert('Survey list is full (max 2000).'); return false; }
            if (!added) { alert('Already blocked.'); return false; }
        });
    }
    function adminAllow() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('Paste survey link(s) or domain(s) to ALLOW.\nThe blocklist (domains, keywords, surveys, logos) is totally ignored for them.\n(link with survey ID = only that survey; link with a path = everything under that path; domain = whole domain)');
        if (!raw) return;
        const keys = [], bad = [];
        raw.split(/[\s,]+/).filter(Boolean).forEach(t => {
            if (/^https?:\/\//i.test(t)) {
                let u;
                try { u = new URL(t); } catch (e) { bad.push(t); return; }
                const h = u.hostname.toLowerCase().replace(/^www\./, '');
                let k = projectKeyFromHref(t) || linkKeyFromUrl(t);
                if (!k) { const hp = hostPathOf(t); k = hp.includes('/') ? 'p::' + hp : 'd::' + h; }
                if (!keys.includes(k)) keys.push(k);
            } else {
                const d = cleanList([t], 'd')[0];
                if (!d) { bad.push(t); return; }
                if (!keys.includes('d::' + d)) keys.push('d::' + d);
            }
        });
        if (bad.length) alert('Skipped:\n' + bad.join('\n'));
        if (!keys.length) return;
        if (!confirm('ALLOW (ignore the whole blocklist) for:\n\n' + keys.join('\n') + '\n\nContinue?')) return;
        publishChange(cur => {
            cur.allow = Array.isArray(cur.allow) ? cur.allow : [];
            let added = 0;
            keys.forEach(k => { if (!cur.allow.includes(k)) { cur.allow.push(k); added++; } });
            if (cur.allow.length > 2000) { alert('Allow list is full (max 2000).'); return false; }
            if (!added) { alert('Already allowed.'); return false; }
        });
    }
    function adminRemoveRule() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('Domain, keyword or logo name to REMOVE from the list:');
        if (!raw) return;
        const v = raw.trim().toLowerCase();
        if (BUILTIN_BLOCK.keywords.includes(v) || BUILTIN_BLOCK.domains.includes(v)) {
            alert('"' + v + '" is a BUILT-IN rule inside the script. It cannot be removed from here.\nEdit BUILTIN_BLOCK in the script file and publish a new version.');
            return;
        }
        publishChange(cur => {
            const n1 = cur.domains.length, n2 = cur.keywords.length, n3 = (cur.logos || []).length;
            cur.words = Array.isArray(cur.words) ? cur.words : [];
            const n6 = cur.words.length;
            cur.surveys = Array.isArray(cur.surveys) ? cur.surveys : [];
            const n4 = cur.surveys.length;
            cur.allow = Array.isArray(cur.allow) ? cur.allow : [];
            const n5 = cur.allow.length;
            cur.allow = cur.allow.filter(x => x !== v && String(x).split('::').slice(1).join('::') !== v);
            cur.surveys = cur.surveys.filter(x => x !== v && String(x).split('::').pop() !== v);
            cur.domains = cur.domains.filter(x => x !== v);
            cur.keywords = cur.keywords.filter(x => x !== v);
            cur.words = cur.words.filter(x => x !== v);
            if (Array.isArray(cur.logos)) cur.logos = cur.logos.filter(x => !x || x.n !== v);
            if (cur.domains.length === n1 && cur.keywords.length === n2 && cur.words.length === n6 && (cur.logos || []).length === n3 && cur.surveys.length === n4 && cur.allow.length === n5) { alert('Not found in the list.'); return false; }
        });
    }
    function adminSetMessage() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const m = prompt('Message shown on the block screen:');
        if (m === null) return;
        publishChange(cur => { cur.message = m.slice(0, 300); });
    }
    function adminViewRules() {
        const r = adminRules();
        alert('SAME-TOPIC DOMAINS:\n' + sameTopicHosts().join('\n') + '\n\nVersion: ' + r.v + '\nMessage: ' + (r.msg || '-') + '\n\nDOMAINS (' + r.domains.length + '):\n' + r.domains.slice(0, 80).join('\n') +
            '\n\nKEYWORDS (' + r.keywords.length + '):\n' + r.keywords.slice(0, 80).map(k => k + (STRICT_KW.has(k) ? '  (whole word)' : '')).join('\n') +
            '\n\nEXACT WORDS (' + (r.words || []).length + '):\n' + (r.words || []).slice(0, 80).join('\n') +
            '\n\nALLOWED (blocklist ignored) (' + r.allow.length + '):\n' + r.allow.slice(0, 80).join('\n') +
            '\n\nBLOCKED SURVEYS (' + r.surveys.length + '):\n' + r.surveys.slice(0, 80).join('\n') +
            '\n\nLOGOS (' + r.logos.length + '):\n' + r.logos.slice(0, 80).map(x => x.n).join('\n'));
    }
    function adminSetToken() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const t = prompt('Paste your GitHub fine-grained token (stored only in this browser):');
        if (!t) return;
        gSet(TOKEN_KEY, t.trim());
        alert('Token saved in this browser only.');
    }

    function licenseMutate(act, id, cb, nm, days) {
        if (!ID_RE.test(id)) { cb(false, 'Invalid ID format.'); return; }
        if (id === getClientId() && act !== 'allow') { cb(false, 'This is your own admin browser. It cannot be blocked or removed from here.'); return; }
        publishChange(cur => {
            cur.license = (cur.license && typeof cur.license === 'object') ? cur.license : {};
            const L = cur.license;
            L.enforce = !!L.enforce;
            L.active = Array.isArray(L.active) ? L.active : [];
            L.blocked = Array.isArray(L.blocked) ? L.blocked : [];
            L.names = (L.names && typeof L.names === 'object' && !Array.isArray(L.names)) ? L.names : {};
            L.expiry = (L.expiry && typeof L.expiry === 'object' && !Array.isArray(L.expiry)) ? L.expiry : {};
            const before = JSON.stringify([L.active, L.blocked, L.names, L.expiry]);
            L.active = L.active.filter(x => x !== id);
            L.blocked = L.blocked.filter(x => x !== id);
            delete L.expiry[id];
            if (act === 'allow') {
                L.active.push(id);
                /* v17.05: subscription starts the moment the admin approves. days = 0 -> no expiry. Default 30. */
                const d = (days === undefined || days === null) ? 30 : Number(days);
                if (d > 0) L.expiry[id] = Date.now() + d * DAY;
            }
            else if (act === 'block') L.blocked.push(id);
            if (L.active.length > 2000 || L.blocked.length > 2000) { alert('List is full (max 2000).'); return false; }
            if (nm && (act === 'allow' || act === 'block')) L.names[id] = String(nm).replace(/[\u0000-\u001f]/g, ' ').trim().slice(0, 40);
            if (JSON.stringify([L.active, L.blocked, L.names, L.expiry]) === before) return false;
        }, { onEnd: (ok, msg) => cb(ok, msg || (ok ? 'Done.' : 'No change.')) });
    }
    function adminToggleLicenseEnforce() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const now = licenseInfo().enforce;
        const q = now
            ? 'Turn license enforcement OFF?\nEvery ID that is not blocked will get all features again.'
            : 'Turn license enforcement ON?\nEvery ID that is NOT in the Allow list becomes PENDING and loses ALL features within ~5-10 minutes.\nAllow your existing employees first.';
        if (!confirm(q)) return;
        publishChange(cur => {
            cur.license = (cur.license && typeof cur.license === 'object') ? cur.license : {};
            cur.license.active = Array.isArray(cur.license.active) ? cur.license.active : [];
            cur.license.blocked = Array.isArray(cur.license.blocked) ? cur.license.blocked : [];
            cur.license.enforce = !cur.license.enforce;
        });
    }
    function adminActivateId() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('Access ID to ALLOW:');
        if (!raw) return;
        const v = raw.trim().toLowerCase();
        if (!ID_RE.test(v)) { alert('Invalid ID format.'); return; }
        const dRaw = prompt('Subscription days from today (default 30, 0 = no expiry):', '30');
        if (dRaw === null) return;
        const days = Number(dRaw);
        if (!Number.isFinite(days) || days < 0 || days > 3650) { alert('Invalid number of days.'); return; }
        if (!confirm('ALLOW ID ' + v + (days > 0 ? ' for ' + days + ' days?' : ' with NO expiry?'))) return;
        licenseMutate('allow', v, (ok, msg) => alert(msg), '', days);
    }
    function adminRevokeId() {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        const raw = prompt('Access ID to REMOVE from both lists (it becomes Pending):');
        if (!raw) return;
        const v = raw.trim().toLowerCase();
        if (!ID_RE.test(v)) { alert('Invalid ID format.'); return; }
        if (!confirm('REMOVE ID ' + v + ' from both lists?')) return;
        licenseMutate('remove', v, (ok, msg) => alert(msg));
    }
    function adminViewLicense() {
        const lic = licenseInfo();
        alert('Enforce: ' + (lic.enforce ? 'ON' : 'OFF') + '\n\nALLOWED IDs (' + lic.active.length + '):\n' + lic.active.slice(0, 100).map(i => i + (lic.expiry[i] ? '  until ' + fmtDT(lic.expiry[i]) + (isExpiredId(i, lic) ? '  (EXPIRED)' : '') : '  (no expiry)')).join('\n') +
            '\n\nBLOCKED IDs (' + lic.blocked.length + '):\n' + lic.blocked.slice(0, 100).join('\n'));
    }

    function closePanel() {
        if (panelHost) { try { panelHost.remove(); } catch (e) {} panelHost = null; }
    }
    function openLicensePanel(kind) {
        if (!adminUnlocked()) { alert('Login first.'); return; }
        if (!document.documentElement) { alert('Page is not ready yet.'); return; }
        closePanel();
        const TITLES = { pending: '🟡 Pending IDs (waiting for approval)', allow: '🟢 Admin Allow List', block: '🔴 Admin Block List' };
        const EMPTY = {
            pending: 'No pending ID. (Only IDs that reported in the last 30 days are listed.)',
            allow: 'The Allow list is empty.',
            block: 'The Block list is empty.'
        };
        const me = getClientId();
        let users = {}, busy = false;

        panelHost = document.createElement('div');
        panelHost.style.cssText = 'all:initial;';
        const root = panelHost.attachShadow({ mode: 'closed' });
        const wrap = mk('div', 'position:fixed;top:0;left:0;width:100%;height:100%;background:rgba(0,0,0,.75);z-index:2147483647;display:flex;align-items:center;justify-content:center;font-family:sans-serif;padding:12px;box-sizing:border-box;');
        const card = mk('div', 'background:#fff;color:#111;padding:16px;border-radius:12px;max-width:780px;width:100%;box-sizing:border-box;max-height:92vh;display:flex;flex-direction:column;');
        card.appendChild(mk('h3', 'margin:0 0 6px;font-size:17px;color:#111;', TITLES[kind]));
        const note = mk('div', 'font-size:13px;min-height:18px;margin:0 0 8px;font-weight:600;color:#333;word-break:break-word;', 'Loading…');
        card.appendChild(note);
        const list = mk('div', 'overflow:auto;flex:1;border-top:1px solid #ddd;');
        card.appendChild(list);
        const foot = mk('div', 'display:flex;gap:10px;justify-content:flex-end;margin-top:10px;flex-wrap:wrap;');
        const btnCss = (bg, fg) => 'background:' + bg + ';color:' + fg + ';border:none;padding:8px 14px;border-radius:6px;font-weight:bold;cursor:pointer;font-size:13px;';
        const refreshBtn = mk('button', btnCss('#ddd', '#000'), 'Reload');
        refreshBtn.onclick = () => { if (!busy) load(); };
        const closeBtn = mk('button', btnCss('#333', '#fff'), 'Close');
        closeBtn.onclick = closePanel;
        foot.appendChild(refreshBtn);
        foot.appendChild(closeBtn);
        card.appendChild(foot);
        wrap.appendChild(card);
        root.appendChild(wrap);
        document.documentElement.appendChild(panelHost);

        const setNote = (msg, ok) => {
            note.textContent = msg;
            note.style.color = ok === true ? '#0a7a35' : ok === false ? '#b02a37' : '#333';
        };
        function doAction(act, id) {
            if (busy) return;
            let days;
            if (act === 'allow') {
                const dRaw = prompt('Subscription days from today (default 30, 0 = no expiry):', '30');
                if (dRaw === null) return;
                days = Number(dRaw);
                if (!Number.isFinite(days) || days < 0 || days > 3650) { alert('Invalid number of days.'); return; }
            }
            const what = { allow: 'ALLOW' + (days > 0 ? ' for ' + days + ' days' : ' (no expiry)'), block: 'BLOCK', unblock: 'UNBLOCK (the ID goes back to Pending)', remove: 'REMOVE from the list (the ID becomes Pending)' }[act];
            if (!confirm(what + '\n\nAccess ID: ' + id + (((users[id] && users[id].name) || licenseInfo().names[id]) ? '\nName: ' + ((users[id] && users[id].name) || licenseInfo().names[id]) : ''))) return;
            busy = true;
            setNote('Publishing…');
            licenseMutate(act, id, (ok, msg) => {
                busy = false;
                render();
                setNote(msg, ok);
            }, (users[id] && users[id].name) || '', days);
        }
        function render() {
            list.textContent = '';
            const lic = licenseInfo();
            let ids;
            if (kind === 'allow') ids = lic.active.slice();
            else if (kind === 'block') ids = lic.blocked.slice();
            else ids = Object.keys(users).filter(id => !isActiveId(id, lic) && !lic.blocked.includes(id));   // v17.05: expired IDs show up as pending
            ids.sort((a, b) => ((users[b] && users[b].last_seen) || 0) - ((users[a] && users[a].last_seen) || 0));
            const nameOf = (id) => ((users[id] && users[id].name) || lic.names[id] || '');
            const allowedByName = {};
            lic.active.forEach(a => { const n = nameOf(a).toLowerCase(); if (n) allowedByName[n] = a; });
            if (!ids.length) { list.appendChild(mk('div', 'padding:16px;font-size:13px;color:#555;', EMPTY[kind])); return; }
            ids.forEach(id => {
                const u = users[id] || {};
                const row = mk('div', 'display:flex;gap:10px;align-items:center;justify-content:space-between;flex-wrap:wrap;padding:10px 4px;border-bottom:1px solid #eee;');
                const info = mk('div', 'min-width:0;flex:1 1 260px;');
                const nm = nameOf(id);
                info.appendChild(mk('div', 'font-size:15px;font-weight:700;word-break:break-word;color:#111;', (nm || '(no name)') + (id === me ? '   (this browser)' : '')));
                info.appendChild(mk('div', 'font:12px monospace;color:#333;word-break:break-all;', id));
                const oldId = (kind === 'pending' && nm) ? allowedByName[nm.toLowerCase()] : '';
                if (oldId && oldId !== id) info.appendChild(mk('div', 'font-size:12px;color:#b25e00;font-weight:600;', '⚠️ Same name as Allowed ID ' + oldId + ' (probably a re-install). Allow this one, then Remove the old one.'));
                info.appendChild(mk('div', 'font-size:11px;color:#666;', 'First seen: ' + (u.first_seen ? fmtDT(u.first_seen) : '-') + '   |   Last report: ' + (u.last_seen ? fmtDT(u.last_seen) : '-')));
                {
                    const ex = lic.expiry[id];
                    if (ex) info.appendChild(mk('div', 'font-size:12px;font-weight:700;color:' + (ex <= Date.now() ? '#b02a37' : '#0a7a35') + ';', ex <= Date.now() ? '⏰ Subscription EXPIRED: ' + fmtDT(ex) : '✅ Subscription until: ' + fmtDT(ex)));
                    else if (kind === 'allow') info.appendChild(mk('div', 'font-size:12px;color:#555;', '♾️ No expiry'));
                }
                row.appendChild(info);
                const btns = mk('div', 'display:flex;gap:6px;flex-wrap:wrap;');
                const add = (label, bg, fg, act, disabled) => {
                    const b = mk('button', btnCss(bg, fg) + (disabled ? 'opacity:.35;cursor:not-allowed;' : ''), label);
                    b.disabled = !!disabled;
                    b.onclick = () => doAction(act, id);
                    btns.appendChild(b);
                };
                if (kind === 'pending') { add(lic.expiry[id] ? 'Renew' : 'Allow', '#1e7e34', '#fff', 'allow'); add('Block', '#b02a37', '#fff', 'block', id === me); }
                else if (kind === 'allow') { add('Renew', '#0b5ed7', '#fff', 'allow'); add('Block', '#b02a37', '#fff', 'block', id === me); add('Remove', '#ddd', '#000', 'remove', id === me); }
                else { add('Unblock', '#1e7e34', '#fff', 'unblock'); add('Remove', '#ddd', '#000', 'remove'); }
                row.appendChild(btns);
                list.appendChild(row);
            });
        }
        function load() {
            setNote('Loading…');
            refreshAdminList(true, () => {
                trackAdminGet('/users?days=30', (st, txt, err) => {
                    let msg = '', ok = true;
                    if (err || st !== 200) {
                        ok = false;
                        msg = (err || (st === 401 || st === 403 ? 'Server refused the token (HTTP ' + st + ').' : 'Server error HTTP ' + st)) +
                              (kind === 'pending' ? ' The Pending list needs the server.' : ' Names and times are not shown.');
                    } else {
                        try {
                            const j = JSON.parse(txt);
                            users = {};
                            (j.users || []).forEach(u => { if (u && ID_RE.test(String(u.id))) users[u.id] = u; });
                        } catch (e) { ok = false; msg = 'Bad server response.'; }
                    }
                    render();
                    if (ok) {
                        const lic = licenseInfo();
                        setNote(kind === 'pending' ? 'Enforcement is ' + (lic.enforce ? 'ON' : 'OFF') + '. Pending IDs: ' + list.children.length : 'Enforcement is ' + (lic.enforce ? 'ON' : 'OFF') + '.', undefined);
                        if (kind === 'pending' && list.children.length === 1 && !Object.keys(users).length) setNote('No data from the server yet.', undefined);
                    } else setNote(msg, false);
                });
            });
        }
        load();
    }

    /* =====================================================================
     * INIT
     * ===================================================================== */
    function onReady(fn) {
        if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', fn, { once: true });
        else fn();
    }

    function snapshotOnce() {
        try {
            if (gGet(BACKUP_KEY, null) !== null) return;
            const locks = gGet(LOCKS_KEY, null), log = gGet(LOG_KEY, null);
            if (locks === null && log === null) return;
            gSet(BACKUP_KEY, { ts: Date.now(), locks: locks, log: log });
        } catch (e) {}
    }

    /* v17.04: remember that this tab passed through a router page after the current survey session's last activity */
    function markRouterSeen() {
        if (!tabId) return;
        mutateActive(list => {
            const e = list.find(x => x.tabId === tabId);
            if (!e) return null;
            e.routerAt = Date.now();
            return list;
        });
    }

    function startFeatures() {
        if (featuresStarted) return;
        featuresStarted = true;

        try { adminCheck(); } catch (e) { dbg('admin check error', e); }
        onReady(() => { try { adminCheck(); } catch (e) {} });
        setInterval(() => { try { adminCheck(); } catch (e) {} }, INSTANT_TICK_MS);
        installInstantTriggers();
        installLinkClickBlock();
        onReady(() => { try { logoScanTick(); } catch (e) {} });
        setInterval(() => { try { logoScanTick(); } catch (e) {} }, 1000);

        if (hostIs('lootwalls.com')) {
            /* v16.25: run at once (document-start) - the status page can redirect away before DOMContentLoaded, and the
               completion was never recorded. */
            try { lootwallsTick(); } catch (e) { dbg('loot tick error', e); }
            setInterval(() => { try { lootwallsTick(); } catch (e) {} }, 500);
            onReady(() => { try { lootwallsTick(); } catch (e) {} });
            return;
        }
        if (isRouterDomain) { try { markRouterSeen(); } catch (e) {} return; }

        noteSeen();
        observeRoots([document]);
        setInterval(pollTick, POLL_MS);
        window.addEventListener('popstate', () => { scheduleScan(200) });
        window.addEventListener('hashchange', () => { scheduleScan(200) });
        document.addEventListener('visibilitychange', () => {
            if (!document.hidden) { heartbeat(); scheduleScan(300); }
        });
        onReady(() => scheduleScan(300));
        dbg('features started v' + scriptVersion(), { tabId: tabId, host: host });
    }

    function start() {
        if (started) return;
        started = true;
        snapshotOnce();
        syncLockDays();
        registerMenu(true);
        document.addEventListener('visibilitychange', () => { if (!document.hidden) registerMenu(true); });

        refreshAdminList(false);
        try { trackInit(); } catch (e) { dbg('track init error', e); }
        onReady(() => setTimeout(askNameOnce, 4000));
        setInterval(() => refreshAdminList(false), 30 * 1000);
        setInterval(() => { if (curStatus === 'blocked') renderLicenseBlock(); }, 2000);
        setInterval(() => { try { if (licenseStatus() !== curStatus) applyGate(); } catch (e) {} }, 30 * 1000);   // v17.05: subscription end

        applyGate();
        dbg('started v' + scriptVersion(), { tabId: tabId, host: host, status: curStatus });
    }

    function init() {
        /* v16.64: check the address at once (synchronously), before the tab data has loaded; remembered for the next page of a redirect chain */
        let earlyHit = null;
        try { installNavGuard(); } catch (e) {}
        try {
            if (!taintExempt()) {
                const rl = adminRules();
                earlyHit = matchAdmin(location.href, rl);
                if (!earlyHit && document.referrer && /^https?:/i.test(document.referrer)) {
                    const rh = matchAdmin(document.referrer, rl);
                    if (rh) earlyHit = { type: rh.type + ' (referrer)', rule: rh.rule, msg: rh.msg };
                }
            }
        } catch (e) {}
        /* v16.66: show the red screen RIGHT NOW (before the tab data loads) if the access status already allows features */
        if (earlyHit) { try { if (licenseStatus() === 'active') applyAdminBlock(earlyHit, true); } catch (e) {} }
        loadTabData(function () {
            tabId = initTabId();
            tabReady = true;
            if (earlyHit) taintMark(earlyHit);
            if (pendingTaint) { tabSet('taint', pendingTaint); pendingTaint = null; }
            start();
        });
    }

    init();
})();