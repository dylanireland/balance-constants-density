/* cover.c: finds the sets G(i,k) and R(i) of Propositions 5.1 and 7.1 of the paper "Every rational number in [0.41,1/2] is a balance constant".
   Only whole numbers are used (64 and 128 bits), and all ends of intervals are rounded inwards.  The proofs do not depend on this program: verify.py and
   second_check.py test the sets that it writes.

     cc -O2 -o cover cover.c
     ./cover words_41_100.txt 41 100 12200 285 28 21 20  30 cover_41_100.txt
     ./cover words_5_12.txt    5  12 12200 240 12 11 10  80 cover_5_12.txt
     ./cover words_79_200.txt 79 200 13500  50  0  1  1 100 cover_79_200.txt

   The arguments are WORDS P Q S0 M K R1 R2 DROP OUT:
   WORDS  file with the words
   P/Q    the limit c
   S0     first point of the grid, in units of 1/100000; s_(i+1) = s_i + ceil(s_i/M), until s_N >= 1/s_0
   K      number of the last credit; g_0 = 1000, g_(k+1) = g_k R1/R2, rounded; K = 0 means that there is no condition on heights
   DROP   intervals [a,b] with b <= a (1 + DROP/10000) are left out
   OUT    the result: limit, unit, credits, words, grid, and for every cell i one line for each G(i,k) and one for R(i) with the ends of the intervals */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 xx;
#define UNIT 100000LL
#define MAXW 200
#define MAXP 40
#define MAXN 3000
#define MAXI 3000

static char name[MAXW][24]; static int nw, np[MAXW], neutral[MAXW];
static ll M[MAXW][4], P[MAXW][MAXP][4], D[MAXW], z1[MAXW], z2[MAXW], S[MAXN + 1], g[100], CN, CD; static int N, K, DROP, LO, HI;
struct set { int n; int *v; };                                 /* closed intervals [v[2x], v[2x+1]], increasing */
static struct set *G, *R, *V, *far_; static short (*cells)[MAXW][2]; static signed char (*credit)[MAXW][100];

static void stop(const char *why) { puts(why); exit(1); }
static ll gcd(ll a, ll b) { while (b) { ll c = a % b; a = b; b = c; } return a; }
static ll down(xx a, xx b) { if (b < 0) { a = -a; b = -b; } xx q = a / b; if (a % b < 0) q--; return (ll)q; }
static ll up(xx a, xx b) { return -down(-a, b); }

/* matrix of a word and the matrices of its pairs, by counting paths */
static void analyse(int w) {
  int n = strlen(name[w]), lo[32] = {0}, hi[32] = {1}; static ll from[2][32][32], to[2][32][32]; memset(from, 0, sizeof from); memset(to, 0, sizeof to);
  for (int k = 0; k < n; k++) { char c = name[w][k]; lo[k + 1] = lo[k] + (c == 'L' || c == 'F'); hi[k + 1] = hi[k] + (c == 'L' || c == 'E'); if (hi[k + 1] <= lo[k + 1]) stop("not a word"); }
  if (hi[n] != lo[n] + 1) stop("not a word");
  for (int a = 0; a < 2; a++) {
    from[a][0][a] = 1; for (int k = 0; k < n; k++) for (int i = lo[k]; i <= hi[k]; i++) for (int d = 0; d < 2; d++) if (i + d >= lo[k + 1] && i + d <= hi[k + 1]) from[a][k + 1][i + d] += from[a][k][i];
    to[a][n][lo[n] + a] = 1; for (int k = n - 1; k >= 0; k--) for (int i = lo[k]; i <= hi[k]; i++) for (int d = 0; d < 2; d++) if (i + d >= lo[k + 1] && i + d <= hi[k + 1]) to[a][k][i] += to[a][k + 1][i + d];
  }
  for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) M[w][2 * a + b] = from[a][n][lo[n] + b];
  for (int k = 1; k < n; k++) for (int i = lo[k] + 1; i <= hi[k]; i++, np[w]++) { if (np[w] == MAXP) stop("too many pairs"); for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) { ll c = 0; for (int j = lo[k]; j < i; j++) c += from[a][k][j] * to[b][k][j]; P[w][np[w]][2 * a + b] = c; } }
  ll e = gcd(gcd(M[w][0], M[w][1]), gcd(M[w][2], M[w][3])), det = M[w][0] * M[w][3] - M[w][1] * M[w][2]; if (det <= 0) stop("determinant");
  D[w] = det / (e * e); z1[w] = (M[w][0] + M[w][1]) / e; z2[w] = (M[w][2] + M[w][3]) / e; neutral[w] = z1[w] == D[w] && z2[w] == D[w] && D[w] >= 2;
}
static void put(struct set *s, const int *v, int n) { s->v = realloc(s->v, (n ? n : 1) * 2 * sizeof(int)); if (!s->v) stop("memory"); memcpy(s->v, v, 2 * n * sizeof(int)); s->n = n; }
static int meet(const int *a, int n, const int *b, int m, int *out) {
  int i = 0, j = 0, k = 0;
  while (i < n && j < m) { int lo = a[2 * i] > b[2 * j] ? a[2 * i] : b[2 * j], hi = a[2 * i + 1] < b[2 * j + 1] ? a[2 * i + 1] : b[2 * j + 1]; if (lo <= hi) { if (k == MAXI) stop("too many intervals"); out[2 * k] = lo; out[2 * k++ + 1] = hi; } if (a[2 * i + 1] < b[2 * j + 1]) i++; else j++; }
  return k;
}
static int cmp(const void *a, const void *b) { const int *x = a, *y = b; return x[0] < y[0] ? -1 : x[0] > y[0]; }
/* all whole numbers x with A x + B UNIT <= 0, intersected with [*lo,*hi] */
static void half(xx A, xx B, xx *lo, xx *hi) {
  if (A == 0) { if (B > 0) *hi = *lo - 1; return; }
  if (A > 0) { xx z = -B * UNIT, q = z / A; if (z % A < 0) q--; if (q < *hi) *hi = q; }
  else { xx z = B * UNIT, q = z / -A; if (z % -A > 0) q++; if (q > *lo) *lo = q; }
}
/* the t that can be continued by some word as in (b) */
static int covered(int i, int k, int *out) {
  static int cur[2 * MAXI + 8], tmp[2 * MAXI + 8], all[200000][2]; int na = 0;
  for (int w = 0; w < nw; w++) {
    int kk = credit[i][w][k]; if (kk < 0 || cells[i][w][0] < 0) continue;
    struct set *v = &V[i * nw + w]; int n = v->n; memcpy(cur, v->v, 2 * n * sizeof(int));
    for (int r = cells[i][w][0]; r <= cells[i][w][1] && n; r++) { struct set *h = &G[r * (K + 1) + kk]; n = meet(cur, n, h->v, h->n, tmp); memcpy(cur, tmp, 2 * n * sizeof(int)); }
    for (int x = 0; x < n; x++) {
      xx t = cur[2 * x], u = cur[2 * x + 1]; ll a = up(UNIT * (M[w][0] * t + M[w][1] * UNIT), M[w][2] * t + M[w][3] * UNIT), b = down(UNIT * (M[w][0] * u + M[w][1] * UNIT), M[w][2] * u + M[w][3] * UNIT);
      if (a < LO) a = LO; if (b > HI) b = HI; if (a < b) { if (na == 200000) stop("too many pieces"); all[na][0] = a; all[na++][1] = b; }
    }
  }
  qsort(all, na, sizeof *all, cmp); int n = 0;
  for (int x = 0; x < na; x++) { if (n && all[x][0] <= out[2 * n - 1]) { if (all[x][1] > out[2 * n - 1]) out[2 * n - 1] = all[x][1]; } else { if (n == MAXI) stop("too many intervals"); out[2 * n] = all[x][0]; out[2 * n++ + 1] = all[x][1]; } }
  return n;
}
static void prepare(void) {
  static int a1[2 * MAXI + 8], a2[2 * MAXI + 8];
  for (int i = 0; i < N; i++) {
    ll u = down((xx)CN * UNIT * UNIT, (xx)(CD - CN) * S[i + 1]), v = up((xx)(CD - CN) * UNIT * UNIT, (xx)CN * S[i]); int n = 0;            /* condition (a) */
    if (u >= LO) { a1[0] = LO; a1[1] = u < HI ? u : HI; n = 1; } if (v <= HI) { a1[2 * n] = v > LO ? v : LO; a1[2 * n + 1] = HI; n++; }
    put(&far_[i], a1, n);
    for (int w = 0; w < nw; w++) {
      xx p0 = (xx)S[i] * M[w][0] + UNIT * M[w][2], q0 = (xx)S[i] * M[w][1] + UNIT * M[w][3], p1 = (xx)S[i + 1] * M[w][0] + UNIT * M[w][2], q1 = (xx)S[i + 1] * M[w][1] + UNIT * M[w][3];
      cells[i][w][0] = cells[i][w][1] = -1;                    /* the cells that contain [s]W for the s of the cell */
      if (p0 * UNIT >= S[0] * q0 && p1 * UNIT <= S[N] * q1) {
        int lo = 0, hi = N; while (hi - lo > 1) { int z = (lo + hi) / 2; if (S[z] * q0 <= p0 * UNIT) lo = z; else hi = z; } cells[i][w][0] = lo;
        lo = 0; hi = N; while (hi - lo > 1) { int z = (lo + hi) / 2; if (S[z] * q1 < p1 * UNIT) lo = z; else hi = z; } cells[i][w][1] = lo;
      }
      credit[i][w][0] = 0;                                     /* the largest k' that (b) allows for k, or -1 */
      if (K) for (int k = 0; k <= K; k++) { int best = neutral[w] ? k : -1; for (int kk = best + 1; kk <= K; kk++) { int ok = 1; for (int e = 0; e < 2; e++) { ll s = S[i + e]; if ((xx)D[w] * (s + UNIT) * g[kk] * 10000 > (xx)9999 * g[k] * (s * z1[w] + UNIT * z2[w])) ok = 0; } if (!ok) break; best = kk; } credit[i][w][k] = best; }
      n = 1; a1[0] = LO; a1[1] = HI;                           /* the t' for which all pairs of the word are far for all s of the cell */
      for (int p = 0; p < np[w] && n; p++) {
        xx lo1 = LO, hi1 = HI, lo2 = LO, hi2 = HI;
        for (int e = 0; e < 2; e++) {
          xx s = S[i + e], u1 = s * P[w][p][0] + UNIT * P[w][p][2], u2 = s * P[w][p][1] + UNIT * P[w][p][3], d1 = s * M[w][0] + UNIT * M[w][2], d2 = s * M[w][1] + UNIT * M[w][3];
          if (lo1 <= hi1) half(CD * u1 - CN * d1, CD * u2 - CN * d2, &lo1, &hi1);
          if (lo2 <= hi2) half((CD - CN) * d1 - CD * u1, (CD - CN) * d2 - CD * u2, &lo2, &hi2);
        }
        int b[4], nb = 0; if (lo1 <= hi1) { b[0] = lo1; b[1] = hi1; nb = 1; }
        if (lo2 <= hi2) { if (nb && lo2 < b[0]) { b[2] = b[0]; b[3] = b[1]; b[0] = lo2; b[1] = hi2; } else { b[2 * nb] = lo2; b[2 * nb + 1] = hi2; } nb++; }
        n = meet(a1, n, b, nb, a2); memcpy(a1, a2, 2 * n * sizeof(int));
      }
      put(&V[i * nw + w], a1, n);
    }
  }
}
int main(int argc, char **argv) {
  if (argc != 11) stop("see the first lines of cover.c");
  FILE *f = fopen(argv[1], "r"); if (!f) stop("no words"); while (nw < MAXW && fscanf(f, "%23s", name[nw]) == 1) analyse(nw++); fclose(f);
  CN = atoll(argv[2]); CD = atoll(argv[3]); S[0] = atoll(argv[4]); ll m = atoll(argv[5]), r1 = atoll(argv[7]), r2 = atoll(argv[8]); K = atoi(argv[6]); DROP = atoi(argv[9]);
  while ((xx)S[N] * S[0] < (xx)UNIT * UNIT) { if (N == MAXN) stop("too many cells"); S[N + 1] = S[N] + (S[N] + m - 1) / m; N++; }
  LO = S[0]; HI = S[N]; g[0] = 1000; for (int k = 0; k < K; k++) g[k + 1] = (r1 * g[k] + r2 / 2) / r2;
  G = calloc(N * (K + 1), sizeof *G); R = calloc(N, sizeof *R); V = calloc((long)N * nw, sizeof *V); far_ = calloc(N, sizeof *far_); cells = malloc(N * sizeof *cells); credit = malloc(N * sizeof *credit);
  prepare(); for (int i = 0; i < N; i++) for (int k = 0; k <= K; k++) put(&G[i * (K + 1) + k], far_[i].v, far_[i].n);
  static int c1[2 * MAXI + 8], c2[2 * MAXI + 8]; int changed = 1, rounds = 0; long total = 0;
  while (changed) {                                            /* take away what cannot be continued until nothing changes */
    changed = 0; rounds++; total = 0;
    for (int i = 0; i < N; i++) for (int k = 0; k <= K; k++) {
      struct set *s = &G[i * (K + 1) + k]; if (!s->n) continue; int n = covered(i, k, c1), z = 0; n = meet(c1, n, s->v, s->n, c2);
      for (int x = 0; x < n; x++) if ((ll)c2[2 * x + 1] * 10000 > (ll)c2[2 * x] * (10000 + DROP)) { c1[2 * z] = c2[2 * x]; c1[2 * z + 1] = c2[2 * x + 1]; z++; }
      if (z != s->n || memcmp(c1, s->v, 2 * z * sizeof(int))) { put(s, c1, z); changed = 1; } total += z;
    }
  }
  printf("%d words, %d cells, %d credits: %ld intervals after %d rounds\n", nw, N, K + 1, total, rounds);
  for (int i = 0; i < N; i++) { int n = covered(i, K, c1); put(&R[i], c1, n); }
  f = fopen(argv[10], "w"); if (!f) stop("cannot write"); fprintf(f, "limit %lld %lld\nunit %lld\ncredits", CN, CD, UNIT); for (int k = 0; k <= K; k++) fprintf(f, " %lld", g[k]); fprintf(f, "\nwords"); for (int w = 0; w < nw; w++) fprintf(f, " %s", name[w]);
  fprintf(f, "\ngrid"); for (int i = 0; i <= N; i++) fprintf(f, " %lld", S[i]); fprintf(f, "\n");
  for (int i = 0; i < N; i++) for (int k = 0; k <= K + 1; k++) { struct set *s = k <= K ? &G[i * (K + 1) + k] : &R[i]; fprintf(f, k <= K ? "G" : "R"); for (int x = 0; x < 2 * s->n; x++) fprintf(f, " %d", s->v[x]); fprintf(f, "\n"); }
  fclose(f); return total ? 0 : 1;
}
