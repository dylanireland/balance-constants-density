"""Checks for the paper "Every rational number in [0.41,1/2] is a balance constant".

Python 3.8 or later, no packages, whole numbers and fractions only.
    python3 verify.py           everything, with the covering for 5/12 (less than a minute)
    python3 verify.py full      the same with the covering for 41/100 (some minutes)
1. strips (Lemma 2.1): all strips with at most 7 elements, all linear extensions listed; the example of Section 2
2. words: matrices, turning around (Section 3), heights (Lemma 4.1)
3. the covering for the rational numbers (Proposition 5.1)
4. the covering and the finite ends for the density theorem (Proposition 7.1)
5. partial orders for given rational numbers, made with the covering; linear extensions counted from the relations
6. the numbers in the tables of Section 8 (the proof without a computer)
The last line is CONFIRMED, or the program stops with an error."""
import gzip
import os
import random
import sys
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
STEP = {"U": (0, 0), "L": (1, 1), "E": (0, 1), "F": (1, 0)}     # growth of the two ends of an interval


# ------------------------------------------------------------------------------------------------ 1. strips

def strip_relations(strip):
    """elements ("x", i) and ("y", j); the relations of Lemma 2.1 for a strip given by its intervals"""
    n, s = len(strip) - 1, strip[-1][0]
    t = n - s
    less = [(("x", i), ("x", i + 1)) for i in range(1, s)] + [(("y", j), ("y", j + 1)) for j in range(1, t)]
    for i in range(1, s + 1):
        for j in range(1, t + 1):
            low, high = strip[i + j - 1]
            if i <= low:
                less.append((("x", i), ("y", j)))
            elif i > high:
                less.append((("y", j), ("x", i)))
    return s, t, less


def listed(s, t, less):
    """all linear extensions, one by one, as tuples of elements"""
    elements = [("x", i) for i in range(1, s + 1)] + [("y", j) for j in range(1, t + 1)]
    below = {e: {a for a, b in less if b == e} for e in elements}
    out, order = [], []

    def grow():
        if len(order) == len(elements):
            out.append(tuple(order))
            return
        for e in elements:
            if e not in order and all(a in order for a in below[e]):
                order.append(e)
                grow()
                order.pop()

    grow()
    return out


def all_strips(n):
    """all strips I_0, ..., I_n"""
    out = []

    def grow(now):
        k = len(now)
        l, r = now[-1]
        if k == n:
            if r - l == 1:
                out.append(now + [(l + 1, r)])
            return
        for a in (0, 1):
            for b in (0, 1):
                if l + a < r + b:
                    grow(now + [(l + a, r + b)])

    if n >= 2:
        grow([(0, 0), (0, 1)])
    return out


def paths_of(strip):
    now = [[0]]
    for l, r in strip[1:]:
        now = [p + [p[-1] + d] for p in now for d in (0, 1) if l <= p[-1] + d <= r]
    return now


def check_strips():
    count = 0
    for n in range(2, 8):
        for strip in all_strips(n):
            s, t, less = strip_relations(strip)
            orders = listed(s, t, less)
            as_paths = {tuple(sum(e[0] == "x" for e in o[:k]) for k in range(n + 1)) for o in orders}
            assert len(orders) == len(as_paths) and as_paths == {tuple(p) for p in paths_of(strip)}
            place = [{e: k for k, e in enumerate(o)} for o in orders]
            for i in range(1, s + 1):
                for j in range(1, t + 1):
                    k = i + j - 1
                    y_first = sum(q["y", j] < q["x", i] for q in place)
                    assert y_first == sum(p[k] <= i - 1 for p in as_paths)
                    assert (0 < y_first < len(orders)) == (strip[k][0] < i <= strip[k][1])
            count += 1
    print("1. Lemma 2.1 holds for all %d strips with at most 7 elements" % count)
    s, t, less = strip_relations(make_strip("U", "LELF"))
    orders = listed(s, t, less)
    top, second, total = balance(s, t, less)
    assert (s, t, len(orders), top, second) == (5, 2, 18, F(4, 9), F(7, 18)) and total == 18
    assert [e for e in less if e[0][0] != e[1][0]] == [(("x", 1), ("y", 2)), (("x", 2), ("y", 2))]
    print("   example: 7 elements, 18 linear extensions, balance constant 4/9, next pair 7/18")


# ------------------------------------------------------------------------------------------------ 2. words

class Word:
    def __init__(self, name):
        self.name = name
        levels = [(0, 1)]
        for ch in name:
            levels.append((levels[-1][0] + STEP[ch][0], levels[-1][1] + STEP[ch][1]))
            assert levels[-1][0] < levels[-1][1]
        assert levels[-1][1] == levels[-1][0] + 1
        self.levels = levels
        n, last = len(name), levels[-1][0]
        paths = [[a] for a in (0, 1)]
        for l, r in levels[1:]:
            paths = [p + [p[-1] + d] for p in paths for d in (0, 1) if l <= p[-1] + d <= r]
        self.m = [0, 0, 0, 0]
        for p in paths:
            self.m[2 * p[0] + p[-1] - last] += 1
        self.pairs = []
        for k in range(1, n):
            for i in range(levels[k][0] + 1, levels[k][1] + 1):
                q = [0, 0, 0, 0]
                for p in paths:
                    if p[k] <= i - 1:
                        q[2 * p[0] + p[-1] - last] += 1
                self.pairs.append(tuple(q))
        a, b, c, d = self.m
        e = gcd(gcd(a, b), gcd(c, d))
        det = a * d - b * c
        assert det > 0
        self.det, self.z1, self.z2 = det // (e * e), (a + b) // e, (c + d) // e
        self.neutral = self.z1 == self.z2 == self.det >= 2

    def out(self, t):
        a, b, c, d = self.m
        return (a * t + b) / (c * t + d)

    def back(self, t):
        a, b, c, d = self.m
        return (d * t - b) / (a - c * t)

    def left(self, s):
        a, b, c, d = self.m
        return (s * a + c) / (s * b + d)


TURN = {"U": "L", "L": "U", "E": "F", "F": "E"}


def turned(word):
    return "".join(TURN[c] for c in reversed(word))


def primitive(t):
    return t.numerator, t.denominator


def check_words(names):
    rng = random.Random(1999)
    for name in names:
        w, v = Word(name), Word(turned(name))
        a, b, c, d = w.m
        assert v.m == [a, c, b, d]
        assert sorted(v.pairs) == sorted((p[0], p[2], p[1], p[3]) for p in w.pairs)
        for _ in range(3):                                  # Lemma 4.1
            s = F(rng.randint(1, 60), rng.randint(1, 60))
            t2 = F(rng.randint(1, 60), rng.randint(1, 60))
            t, s2 = w.out(t2), w.left(s)
            (x, y), (x2, y2) = primitive(t), primitive(t2)
            f = (s * x + y) / (s + 1)
            f2 = (s2 * x2 + y2) / (s2 + 1)
            q = w.det * (s + 1) / (s * w.z1 + w.z2)
            g = q * f / f2
            assert g.denominator == 1 and w.det % g.numerator == 0
            assert not w.neutral or (q == 1 and x2 - y2 == w.det // g * (x - y))
    print("2. %d words: matrices, turning around and Lemma 4.1 confirmed" % len(names))


# ------------------------------------------------------------------------------------------------ 3. and 4. coverings

class Cover:
    """the sets G(i,k) and R(i) from a file; ends are whole multiples of 1/unit"""

    def __init__(self, name):
        with gzip.open(os.path.join(HERE, name), "rt", encoding="ascii") as handle:
            lines = handle.read().split("\n")
        self.p, self.q = map(int, lines[0].split()[1:])
        self.unit = int(lines[1].split()[1])
        self.g = [int(x) for x in lines[2].split()[1:]]
        self.words = [Word(x) for x in lines[3].split()[1:]]
        self.grid = [int(x) for x in lines[4].split()[1:]]
        self.N, self.K = len(self.grid) - 1, len(self.g) - 1
        self.sets, at = [], 5
        for _ in range(self.N * (self.K + 2)):
            v = [int(x) for x in lines[at].split()[1:]]
            self.sets.append((v[0::2], v[1::2]))
            at += 1
        assert self.grid == sorted(set(self.grid)) and self.g == sorted(set(self.g)) and self.g[0] > 0

    def G(self, i, k):
        return self.sets[i * (self.K + 2) + k]

    def R(self, i):
        return self.sets[i * (self.K + 2) + self.K + 1]

    def cells_of(self, w, i):
        """indices of cells that together contain [s]W for all s of the cell i, or None"""
        a, b, c, d = w.m
        u, grid = self.unit, self.grid
        p0, q0 = grid[i] * a + u * c, grid[i] * b + u * d
        p1, q1 = grid[i + 1] * a + u * c, grid[i + 1] * b + u * d
        if p0 * u < grid[0] * q0 or p1 * u > grid[-1] * q1:
            return None
        first = min(bisect_right(grid, p0 * u // q0) - 1, self.N - 1)
        last = max(bisect_left(grid, -(-p1 * u // q1)) - 1, 0)
        return range(first, last + 1)

    def valid(self, w, i):
        """all t' (as closed intervals) for which every pair inside W is far for all s of the cell i"""
        u, p, q = self.unit, self.p, self.q
        a, b, c, d = w.m
        ends = [(s, s * a + u * c, s * b + u * d) for s in (self.grid[i], self.grid[i + 1])]
        now = [(self.grid[0], self.grid[-1])]
        for n1, n2, n3, n4 in w.pairs:
            lo1, hi1 = lo2, hi2 = self.grid[0], self.grid[-1]
            for s, d1, d2 in ends:
                x, y = q * (s * n1 + u * n3), q * (s * n2 + u * n4)
                A, B = x - p * d1, (y - p * d2) * u         # share <= p/q
                if A > 0:
                    hi1 = min(hi1, -B // A)
                elif A < 0:
                    lo1 = max(lo1, -(-B // -A) if B % -A == 0 else B // -A + 1)
                elif B > 0:
                    hi1 = lo1 - 1
                A, B = (q - p) * d1 - x, ((q - p) * d2 - y) * u     # share >= 1 - p/q
                if A > 0:
                    hi2 = min(hi2, -B // A)
                elif A < 0:
                    lo2 = max(lo2, -(-B // -A) if B % -A == 0 else B // -A + 1)
                elif B > 0:
                    hi2 = lo2 - 1
            parts = [z for z in ((lo1, hi1), (lo2, hi2)) if z[0] <= z[1]]
            now = [(max(e, g), min(f, h)) for e, f in now for g, h in parts if max(e, g) <= min(f, h)]
            if not now:
                break
        return sorted(now)

    def credits(self, w, i):
        """for every k the largest k' that condition (b) allows, -1 if there is none"""
        if self.K == 0:
            return [0]                                      # no condition on heights
        best = None
        for s in (self.grid[i], self.grid[i + 1]):
            x, y = w.det * (s + self.unit), s * w.z1 + self.unit * w.z2
            if best is None or x * best[1] > best[0] * y:
                best = (x, y)
        out = [bisect_right(self.g, 9999 * gk * best[1] // (10000 * best[0])) - 1 for gk in self.g]
        return [max(k, x) for k, x in enumerate(out)] if w.neutral else out

    def moves(self, i):
        out = []
        for w in self.words:
            cells = self.cells_of(w, i)
            if cells is not None:
                credit = self.credits(w, i)
                if credit[-1] >= 0:
                    v = self.valid(w, i)
                    if v:
                        out.append((w, cells, credit, v))
        return out

    def reached(self, moves, k):
        """the union of all W[T] for the sets T allowed by (b), as merged intervals (rounded inwards)"""
        u, pieces = self.unit, []
        for w, cells, credit, now in moves:
            kk = credit[k]
            if kk < 0:
                continue
            for r in cells:
                starts, ends = self.sets[r * (self.K + 2) + kk]
                new = []
                for a, b in now:
                    z = bisect_left(ends, a)
                    while z < len(starts) and starts[z] <= b:
                        new.append((a if a > starts[z] else starts[z], b if b < ends[z] else ends[z]))
                        z += 1
                now = new
                if not now:
                    break
            a, b, c, d = w.m
            for x, y in now:
                pieces.append((-(-u * (a * x + b * u) // (c * x + d * u)), u * (a * y + b * u) // (c * y + d * u)))
        pieces.sort()
        lo, hi = [], []
        for a, b in pieces:
            if a > b:
                continue
            if hi and a <= hi[-1]:
                if b > hi[-1]:
                    hi[-1] = b
            else:
                lo.append(a)
                hi.append(b)
        return lo, hi

    def check(self):
        """conditions (a), (b), (b'), (c) of Propositions 5.1 and 7.1"""
        u, p, q, grid = self.unit, self.p, self.q, self.grid
        tested = 0
        for i in range(self.N):
            moves = self.moves(i)
            before = None
            for k in list(range(self.K + 1)) + [None]:
                now = self.R(i) if k is None else self.G(i, k)
                if k is not None:
                    assert now[0], "empty set"
                    if now == before:                       # (b) with the same k' for k - 1 is enough
                        continue
                    for a, b in zip(*now):
                        assert grid[0] <= a <= b <= grid[-1]
                        assert b * grid[i + 1] * (q - p) <= p * u * u or a * grid[i] * p >= (q - p) * u * u
                    before = now
                lo, hi = self.reached(moves, self.K if k is None else k)
                for a, b in zip(*now):
                    z = bisect_right(lo, a) - 1
                    assert z >= 0 and b <= hi[z], (i, k, a, b)
                    tested += 1
        products = []
        for i in range(self.N):
            for j in range(i, self.N):
                if grid[i] * grid[j] > u * u:
                    break
                if grid[i + 1] * grid[j + 1] * (q - p) < p * u * u:
                    continue
                left = [(max(a, grid[i]), min(b, grid[i + 1])) for a, b in zip(*self.R(j)) if a <= grid[i + 1] and b >= grid[i]]
                right = [(max(a, grid[j]), min(b, grid[j + 1])) for a, b in zip(*self.R(i)) if a <= grid[j + 1] and b >= grid[j]]
                products += [(a * c, b * d, a, b, c, d) for a, b in left for c, d in right]
        products.sort()
        end = F(p * u * u, q - p)
        for x in products:
            if x[0] > end:
                break
            end = max(end, x[1])
        assert products[0][0] <= F(p * u * u, q - p) and end >= u * u
        self.products = products
        return tested

    def inside(self, which, t):
        """is the fraction t in the union of intervals?"""
        lo, hi = which
        z = bisect_right(lo, t * self.unit) - 1
        return z >= 0 and t * self.unit <= hi[z]

    def cell(self, s):
        return min(bisect_right(self.grid, s * self.unit) - 1, self.N - 1)


def far(p, q, share):
    return share * q <= p or share * q >= q - p


# ------------------------------------------------------------------------------------------------ 5. given numbers

def continuation(cover, s, t):
    """the word R of Section 6 with R[1] = t"""
    out, k, first = "", cover.K, True
    while first or t != 1:
        i, best = cover.cell(s), None
        if first:
            assert cover.inside(cover.R(i), t)
        for w in cover.words:
            a, b, c, d = w.m
            if d * t <= b or a <= c * t:
                continue
            t2, s2, cells = w.back(t), w.left(s), cover.cells_of(w, i)
            if cells is None:
                continue
            kk = cover.credits(w, i)[k]
            if kk < 0 or not all(cover.inside(cover.G(r, kk), t2) for r in cells):
                continue
            if all(far(cover.p, cover.q, (s * (n[0] * t2 + n[1]) + n[2] * t2 + n[3]) / (s * (a * t2 + b) + c * t2 + d)) for n in w.pairs):
                size = t2.numerator + t2.denominator
                if best is None or size < best[0]:
                    best = (size, w.name, s2, t2, kk)
        assert best is not None
        out, s, t, k, first = out + best[1], best[2], best[3], best[4], False
        assert len(out) < 20000
    return out


def simplest(lo, hi):
    """the fraction with the smallest denominator in [lo, hi]"""
    whole = lo.numerator // lo.denominator
    if lo == whole or whole + 1 <= hi:
        return F(whole if lo == whole else whole + 1)
    return whole + 1 / simplest(1 / (hi - whole), 1 / (lo - whole))


def make_strip(left, right):
    """the strip of Lemma 3.1: a point, two points, the word left turned around, the word right, a point"""
    strip = [(0, 0), (0, 1)]
    for ch in turned(left) + right:
        strip.append((strip[-1][0] + STEP[ch][0], strip[-1][1] + STEP[ch][1]))
    return strip + [(strip[-1][1], strip[-1][1])]


def balance(s, t, less):
    """largest and second largest smaller share of a pair, from the relations alone (sets that are closed downwards)"""
    needx, needy = [0] * (s + 1), [0] * (t + 1)
    for a, b in less:
        if a[0] == "y" and b[0] == "x":
            needx[b[1]] = max(needx[b[1]], a[1])
        elif a[0] == "x" and b[0] == "y":
            needy[b[1]] = max(needy[b[1]], a[1])
    up = [[0] * (t + 1) for _ in range(s + 1)]
    down = [[0] * (t + 1) for _ in range(s + 1)]
    for i in range(s + 1):
        for j in range(t + 1):
            up[i][j] = 1 if i == j == 0 else (up[i - 1][j] if i and needx[i] <= j else 0) + (up[i][j - 1] if j and needy[j] <= i else 0)
    for i in range(s, -1, -1):
        for j in range(t, -1, -1):
            down[i][j] = 1 if (i, j) == (s, t) else (down[i + 1][j] if i < s and needx[i + 1] <= j else 0) + (down[i][j + 1] if j < t and needy[j + 1] <= i else 0)
    total, shares = up[s][t], []
    for i in range(1, s + 1):
        x_first = 0
        for j in range(1, t + 1):
            if needx[i] < j:
                x_first += up[i - 1][j - 1] * down[i][j - 1]
            shares.append(F(min(x_first, total - x_first), total))
    shares.sort(reverse=True)
    return shares[0], shares[1] if len(shares) > 1 else F(0), total


def order_for(cover, p):
    """words V and R for the rational number p"""
    r, u, best = p / (1 - p), cover.unit, None
    for low, high, a, b, c, d in cover.products[::7]:
        if low <= r * u * u <= high:
            x, y = max(F(a, u), r * u / d), min(F(b, u), r * u / c)
            if x <= y:
                s = simplest(x, y)
                size = s.denominator + (r / s).denominator
                if best is None or size < best[0]:
                    best = (size, s)
    s = best[1]
    return s, continuation(cover, r / s, s), continuation(cover, s, r / s)


def check_numbers(cover, numbers):
    print("5. partial orders for given numbers")
    for text in numbers:
        p = F(text)
        s, left, right = order_for(cover, p)
        x, y, less = strip_relations(make_strip(left, right))
        top, second, total = balance(x, y, less)
        assert top == p and second * cover.q <= cover.p
        print("   %-30s %4d elements, number of linear extensions with %d digits, next pair %.4f" % (text, x + y, len(str(total)), second))


def check_ends(cover, name):
    """condition (d) of Proposition 7.1"""
    u, p, q, grid = cover.unit, cover.p, cover.q, cover.grid
    points = [[] for _ in range(cover.N)]
    count = longest = 0
    with open(os.path.join(HERE, name), encoding="ascii") as handle:
        for line in handle:
            word, _, _, *ranges = line.split()
            if word == "-":
                word, w = "", None
                m = (1, 0, 0, 1)
            else:
                levels, table = [(0, 1)], None
                for ch in word:
                    levels.append((levels[-1][0] + STEP[ch][0], levels[-1][1] + STEP[ch][1]))
                assert levels[-1][1] == levels[-1][0] + 1 and all(l < r for l, r in levels)
                n = len(word)
                ahead = []                                  # ahead[a][k][i]: paths from the start a to the point i of level k
                for a in (0, 1):
                    rows = [{a: 1}]
                    for l, r in levels[1:]:
                        rows.append({i: rows[-1].get(i, 0) + rows[-1].get(i - 1, 0) for i in range(l, r + 1)})
                    ahead.append(rows)
                back = [{levels[-1][0]: 1, levels[-1][1]: 1}]        # right odds 1: both ends count once
                for l, r in reversed(levels[:-1]):
                    back.append({i: back[-1].get(i, 0) + back[-1].get(i + 1, 0) for i in range(l, r + 1)})
                back.reverse()
                m = tuple(ahead[a][n][levels[-1][0] + b] for a in (0, 1) for b in (0, 1))
                w = [[sum(ahead[a][k][j] * back[k][j] for j in range(levels[k][0], i)) for a in (0, 1)] for k in range(1, n) for i in range(levels[k][0] + 1, levels[k][1] + 1)]
            t = F(m[0] + m[1], m[2] + m[3])
            for part in ranges:
                first, last = map(int, part.split("-"))
                s1, s2 = grid[first], grid[last + 1]
                ends = [s1, s2]
                e = [F(s * m[0] + u * m[2], s * m[1] + u * m[3]) for s in ends]            # ([s]V, 1) is far
                assert max(e) * (q - p) <= p or min(e) * p >= q - p
                for n1, n2 in (w or []):
                    share = [F(s * n1 + u * n2, s * (m[0] + m[1]) + u * (m[2] + m[3])) for s in ends]
                    assert max(share) * q <= p or min(share) * q >= q - p
                for i in range(first, last + 1):
                    points[i].append(t)
            count, longest = count + 1, max(longest, len(word))
    step = F(51, 50)
    for i in range(cover.N):
        have = sorted(points[i])
        for a, b in zip(*cover.G(i, 0)):
            at = F(a, u)                                    # everything up to here has an end within the factor 51/50
            while at < F(b, u):
                z = [x for x in have if at / step <= x <= at * step]
                assert z, (i, float(at))
                new = max(z) * step
                assert new > at
                at = new
    print("   (d): %d finite ends with at most %d letters" % (count, longest))


# ------------------------------------------------------------------------------------------------ 6. the proof without a computer

def allowed(p, e):
    if e == 1:
        return (1, 3, 4, 5, 6, 7, 8) if p in (1, 9) else (1, 3, 4, 5, 6, 7, 8, 9, 10)
    if e % 2 == 0:
        return (1,) if p != 1 else (2, 3, 4, 5, 6, 7) if e == 10 else (3, 4, 5, 6, 7, 8, 9)
    return (1, 2, 3, 4, 5, 6, 7) if e == 9 else (1, 2, 3, 4, 5, 6, 7, 8, 9)


def class_of(p, e):
    if e == 1:
        return "A" if p in (1, 9) else "B"
    if e % 2 == 0:
        return "E" if p != 1 else "D" if e == 10 else "C"
    return "G" if e == 9 else "F"


def check_hand_proof():
    found, todo = set(), [(2, 1)]
    while todo:
        s = todo.pop()
        if s not in found:
            found.add(s)
            todo += [(s[1], f) for f in allowed(*s)]
    table = {}
    for p, e in found:
        row = tuple((f, class_of(e, f)) for f in allowed(p, e))
        assert table.setdefault(class_of(p, e), row) == row
    # values of the runs beside the centre: two entries on each side are known, the rest lies in (1/11, 11/12)
    step = lambda c, t: (1 / (c + t[1]), 1 / (c + t[0]))
    tail, least = (F(1, 11), F(11, 12)), F(1)
    for p, e in found:
        inner = [step(p, step(o, tail)) for o in range(1, 11) if (o, p) in found and e in allowed(o, p)]
        if (p, e) == (2, 1):
            inner.append(step(2, step(1, tail)))
        for f in allowed(p, e):
            for g in allowed(e, f):
                y = step(f, step(g, tail))
                for x in inner:
                    assert e % 2 or x[1] < y[0] or y[1] < x[0]
                    least = min([least] + [(abs(a - b) if e % 2 == 0 else 1 - abs(a - b)) / (e + a + b) for a in x for b in y])
    assert least >= F(5, 241) > F(1, 50)
    low, high = {c: (F(0), F(1)) for c in table}, {c: (F(0), F(1)) for c in table}
    for _ in range(40):
        low, high = ({c: (min(1 / (f + high[d][1]) for f, d in r), min(1 / (f + high[d][0]) for f, d in r)) for c, r in table.items()},
                     {c: (max(1 / (f + low[d][1]) for f, d in r), max(1 / (f + low[d][0]) for f, d in r)) for c, r in table.items()})
    poly = lambda x: 233 * x * x + 230 * x - 31
    assert poly(low["A"][0]) < 0 < poly(low["A"][1])
    part = {(f, d): (1 / (f + high[d][1]), 1 / (f + high[d][0]), 1 / (f + low[d][1]), 1 / (f + low[d][0])) for r in table.values() for f, d in r}
    print("6. the proof without a computer: values at least 5/241 for all runs beside the centre")
    print("   " + "  ".join("%d%s [%.6f, %.6f]" % (f, d, part[f, d][0], part[f, d][3]) for f, d in sorted(part)))
    gaps, smallest = 0, None
    for c in sorted(table):
        row = sorted(table[c], reverse=True)
        v = [part[x] for x in row]
        size = [v[z + 1][0] - v[z][3] for z in range(len(v) - 1)]
        cells = []
        for z in range(len(v) - 1):
            gap, a, b = v[z + 1][1] - v[z][2], z, z + 1
            assert 0 < gap < F(206, 1000)
            while a > 0 and size[a - 1] < size[z]:
                a -= 1
            while b < len(v) - 1 and size[b] < size[z]:
                b += 1
            lower = (v[z][2] - v[a][1]) / gap
            if c in "AB":
                lower *= (2 + v[z + 1][0]) / (2 + v[a][1])
            q = min(lower, (v[b][2] - v[z + 1][1]) / gap * (1 + v[z][2]) / (1 + v[b][3]))
            cells.append((q, "%d|%d" % (row[z][0], row[z + 1][0])))
        gaps += len(cells)
        if cells:
            smallest = min([smallest] + cells) if smallest else min(cells)
        print("   class %s: min %.6f, max %.6f, %s" % (c, low[c][0], high[c][1], "smallest quotient %.2f (%s)" % (int(min(cells)[0] * 100) / 100, min(cells)[1]) if cells else "no gap"))
    assert gaps == 39 and smallest[0] > F(106, 100)
    m, M = 1 / (1 + high["B"][1]), 1 / (1 + low["B"][0])
    assert F(528, 1000) < m < F(529, 1000) and F(912, 1000) < M < F(913, 1000)


def main():
    full = "full" in sys.argv[1:]
    check_strips()
    rational = Cover("cover_41_100.txt.gz" if full else "cover_5_12.txt.gz")
    density = Cover("cover_79_200.txt.gz")
    check_words(sorted({w.name for w in rational.words + density.words}))
    n = rational.check()
    print("3. covering for %d/%d: %d words, %d cells, %d credits, %d intervals tested, (a), (b), (b') and (c) hold"
          % (rational.p, rational.q, len(rational.words), rational.N, rational.K + 1, n))
    n = density.check()
    print("4. covering for %d/%d: %d words, %d cells, %d intervals tested, (a), (b), (b') and (c) hold" % (density.p, density.q, len(density.words), density.N, n))
    check_ends(density, "ends_79_200.txt")
    numbers = ["%d/%d" % (rational.p, rational.q), "3/7", "4/9", "5/11", "49/100", "4200001/10000000", "123456789/280000001", "271828182845904/600000000000001"]
    check_numbers(rational, numbers + (["4100000001/10000000000"] if full else []))
    check_hand_proof()
    print("CONFIRMED")


if __name__ == "__main__":
    main()
