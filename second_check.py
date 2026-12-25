"""Second check for the paper "Every rational number in [0.41,1/2] is a balance constant".

No code is shared with verify.py, and the coverings are tested in another way: instead of the union of all images, every interval of the
files is walked through from its left end to its right end, and at every point a word is found that continues it.
Python 3.8 or later, no packages.
    python3 second_check.py           with the covering for 5/12 (less than a minute)
    python3 second_check.py full      with the covering for 41/100 (some minutes)
a. random strips: linear extensions counted through order ideals, compared with the paths and with the formulas of Section 3
b. the covering for the rational numbers, conditions (a), (b), (b'), (c)
c. the covering for the density theorem, and its finite ends
d. the partial orders in examples.json, from their relations
e. the proof without a computer: thickness of K from its definition (floating point)
The last line is CONFIRMED, or the program stops with an error."""
import gzip
import json
import pathlib
import random
import sys
from bisect import bisect, insort
from fractions import Fraction

FOLDER = pathlib.Path(__file__).resolve().parent


def levels_of(word, low=0):
    """list of (lowest point, number of points) of the levels"""
    out = [(low, 2)]
    for ch in word:
        a, size = out[-1]
        out.append((a + (ch in "LF"), size + (ch == "E") - (ch == "F")))
    assert out[-1][1] == 2 and min(size for _, size in out) >= 2
    return out


def count_matrix(word, cut=None):
    """2x2 matrix of the numbers of paths; with cut = (level, point) only those paths that are below the point at this level"""
    levels = levels_of(word)
    rows = []
    for start in (0, 1):
        now = [int(start == z) for z in range(2)]
        for k in range(1, len(levels)):
            (a, _), (b, size) = levels[k - 1], levels[k]
            now = [(now[z + b - a] if 0 <= z + b - a < len(now) else 0) + (now[z + b - a - 1] if 0 <= z + b - a - 1 < len(now) else 0) for z in range(size)]
            if cut and cut[0] == k:
                now = [v if b + z < cut[1] else 0 for z, v in enumerate(now)]
        rows.append(tuple(now))
    return rows


class Piece:
    """a word with integer data"""

    def __init__(self, word):
        self.word = word
        (self.a, self.b), (self.c, self.d) = count_matrix(word)
        levels = levels_of(word)
        self.cuts = []
        for k in range(1, len(word)):
            for point in range(levels[k][0] + 1, levels[k][0] + levels[k][1]):
                (x, y), (z, w) = count_matrix(word, (k, point))
                self.cuts.append((x, y, z, w))
        common = 0
        for v in (self.a, self.b, self.c, self.d):
            while v:
                common, v = v, common % v if v else 0
        self.common = common
        self.size = (self.a * self.d - self.b * self.c) // common ** 2
        self.rows = ((self.a + self.b) // common, (self.c + self.d) // common)
        assert self.size > 0
        self.neutral = self.size > 1 and self.rows == (self.size, self.size)


# ---------------------------------------------------------------------------------------------------------- a.

def ideals(masks):
    """number of linear extensions, and the function that counts those with u before v"""
    n = len(masks)
    layers = [{0: 1}]
    for _ in range(n):
        new = {}
        for ideal, ways in layers[-1].items():
            for v in range(n):
                if not ideal >> v & 1 and masks[v] & ~ideal == 0:
                    new[ideal | 1 << v] = new.get(ideal | 1 << v, 0) + ways
        layers.append(new)
    rest = {(1 << n) - 1: 1}
    for layer in reversed(layers[:-1]):
        for ideal in layer:
            rest[ideal] = sum(rest[ideal | 1 << v] for v in range(n) if not ideal >> v & 1 and masks[v] & ~ideal == 0)

    def before(u, v):
        return sum(ways * rest[ideal | 1 << u] for layer in layers[:-1] for ideal, ways in layer.items()
                   if not (ideal >> u | ideal >> v) & 1 and masks[u] & ~ideal == 0)

    return rest[0], before


def order_masks(intervals):
    """elements in the order x_1, ..., x_s, y_1, ..., y_t; masks of the smaller elements, closed under transitivity"""
    n, s = len(intervals) - 1, intervals[-1][0]
    masks = [0] * n
    for i in range(1, s + 1):
        masks[i - 1] |= (1 << (i - 1)) - 1
    for j in range(1, n - s + 1):
        masks[s + j - 1] |= ((1 << (j - 1)) - 1) << s
    for i in range(1, s + 1):
        for j in range(1, n - s + 1):
            low, high = intervals[i + j - 1]
            if i <= low:
                masks[s + j - 1] |= 1 << (i - 1)
            if i > high:
                masks[i - 1] |= 1 << (s + j - 1)
    for _ in range(2):
        for v in range(n):
            for u in range(n):
                if masks[v] >> u & 1:
                    assert masks[u] & ~masks[v] == 0 and not masks[u] >> v & 1      # already transitive, no cycle
    return s, masks


def strip_of(before, after):
    """a point, two points, the word before turned around, the word after, a point"""
    turned = before[::-1].translate(str.maketrans("ULEF", "LUFE"))
    levels = levels_of(turned + after)
    out = [(0, 0)] + [(a, a + size - 1) for a, size in levels]
    return out + [(out[-1][1], out[-1][1])]


def part_a(pieces):
    rng = random.Random(29)
    for _ in range(60):
        some = [rng.choice(pieces) for _ in range(rng.randint(2, 4))]
        word = "".join(p.word for p in some)
        if len(word) > 18:
            continue
        strip = strip_of("", word)
        s, masks = order_masks(strip)
        total, before = ideals(masks)
        left, right = [Fraction(1)], [Fraction(1)]          # odds at the levels between the words
        for p in some:
            left.append((left[-1] * p.a + p.c) / (left[-1] * p.b + p.d))
        for p in reversed(some):
            right.append((p.a * right[-1] + p.b) / (p.c * right[-1] + p.d))
        right.reverse()
        level = 1
        for h, p in enumerate(some):
            inner = levels_of(p.word, strip[level][0])
            cuts = iter(p.cuts)
            for k in range(1, len(p.word)):
                for point in range(inner[k][0] + 1, inner[k][0] + inner[k][1]):
                    x, y, z, w = next(cuts)
                    a, t = left[h], right[h + 1]
                    share = (a * (x * t + y) + z * t + w) / (a * (p.a * t + p.b) + p.c * t + p.d)
                    i, j = point, level + k + 1 - point
                    assert Fraction(before(s + j - 1, i - 1), total) == share
            i, j = strip[level][1], level + 1 - strip[level][1]
            assert Fraction(before(s + j - 1, i - 1), total) == left[h] * right[h] / (1 + left[h] * right[h])
            level += len(p.word)
    print("a. the formulas of Section 3 hold for random products of words (order ideals)")


# ---------------------------------------------------------------------------------------------------------- b. and c.

class Table:
    def __init__(self, file):
        text = gzip.decompress((FOLDER / file).read_bytes()).decode("ascii").splitlines()
        head = {line.split()[0]: line.split()[1:] for line in text[:5]}
        self.p, self.q = map(int, head["limit"])
        self.one = int(head["unit"][0])
        self.credit = list(map(int, head["credits"]))
        self.pieces = [Piece(w) for w in head["words"]]
        self.grid = list(map(int, head["grid"]))
        self.n = len(self.grid) - 1
        assert all(x < y for x, y in zip(self.grid, self.grid[1:])) and all(x < y for x, y in zip(self.credit, self.credit[1:]))
        width = len(self.credit) + 1
        body = [tuple(map(int, line.split()[1:])) for line in text[5:5 + self.n * width]]
        self.good = [body[i * width:(i + 1) * width - 1] for i in range(self.n)]
        self.begin = [body[(i + 1) * width - 1] for i in range(self.n)]

    def setup(self, i):
        """what does not depend on t: for every word the cells of [s]W and the credit after it"""
        s1, s2, one, out = self.grid[i], self.grid[i + 1], self.one, []
        for p in self.pieces:
            u1, v1 = s1 * p.a + one * p.c, s1 * p.b + one * p.d
            u2, v2 = s2 * p.a + one * p.c, s2 * p.b + one * p.d
            if u1 * one < self.grid[0] * v1 or u2 * one > self.grid[-1] * v2:
                continue
            z = bisect(self.grid, u1 * one // v1) - 1
            z = min(z, self.n - 1)
            cells = [z]
            while self.grid[cells[-1] + 1] * v2 < u2 * one:
                cells.append(cells[-1] + 1)
            after = []
            for k, g in enumerate(self.credit):
                if len(self.credit) == 1:
                    after.append(0)
                    continue
                best = k if p.neutral else -1
                for x in range(best + 1, len(self.credit)):
                    if all(p.size * (s + one) * self.credit[x] * 10000 <= 9999 * g * (s * p.rows[0] + one * p.rows[1]) for s in (s1, s2)):
                        best = x
                    else:
                        break
                after.append(best)
            if after[-1] >= 0:
                out.append((p, cells, after))
        return out

    def reach(self, i, p, num, den, end):
        """num/den = t' (in units): largest t'' <= end such that all pairs of the word stay far for t' <= t <= t'' and all s of the cell; None if t' is not allowed"""
        s1, s2, one, a, b = self.grid[i], self.grid[i + 1], self.one, self.p, self.q
        en, ed = end, 1
        for x, y, z, w in p.cuts:
            side = 0
            for s in (s1, s2):
                n1, n2, m1, m2 = b * (s * x + one * z), b * (s * y + one * w) * one, s * p.a + one * p.c, (s * p.b + one * p.d) * one
                value, whole = n1 * num + n2 * den, m1 * num + m2 * den
                here = -1 if value <= a * whole else 1 if value >= (b - a) * whole else 0
                if not here or here == -side:
                    return None
                side = here
                c = a if side < 0 else b - a                   # value - c whole keeps its sign up to its zero
                slope, rest = n1 - c * m1, n2 - c * m2
                if side < 0:
                    slope, rest = -slope, -rest
                if slope < 0 and slope * en + rest * ed < 0:   # it would change its sign before the end
                    en, ed = rest, -slope
        return en, ed

    def walk(self, i, k, ends, tools, order):
        """every point of the intervals can be continued"""
        steps = 0
        for z in range(0, len(ends), 2):
            num, den, last = ends[z], 1, ends[z + 1]
            while num < last * den:
                for place, (p, cells, after) in enumerate(order):
                    kk = after[k]
                    if kk < 0:
                        continue
                    bottom = p.a * self.one * den - p.c * num      # t' = (d t - b)/(a - c t)
                    top = (p.d * num - p.b * self.one * den) * self.one
                    if bottom <= 0 or top <= 0:
                        continue
                    spot, end = top // bottom, None
                    for r in cells:
                        v = self.good[r][kk]
                        y = bisect(v, spot)
                        if y % 2 == 0 and not (y and v[y - 1] * bottom == top):
                            end = None
                            break
                        right = v[y] if y % 2 else v[y - 1]
                        end = right if end is None or right < end else end
                    if end is None or end * bottom <= top:
                        continue
                    far = self.reach(i, p, top, bottom, end)
                    if far is None or far[0] * bottom <= top * far[1]:
                        continue
                    x, y = far
                    num, den = self.one * (p.a * x + p.b * self.one * y), p.c * x + p.d * self.one * y
                    if place:
                        order.insert(0, order.pop(place))
                    steps += 1
                    break
                else:
                    raise AssertionError((i, k, num / den))
        return steps

    def run(self):
        one, a, b, count = self.one, self.p, self.q, 0
        for i in range(self.n):
            tools = self.setup(i)
            order = list(tools)
            old = None
            for k, ends in enumerate(self.good[i]):
                assert ends and all(x <= y for x, y in zip(ends, ends[1:])) and self.grid[0] <= ends[0] and ends[-1] <= self.grid[-1]
                if ends == old:
                    continue
                old = ends
                for z in range(0, len(ends), 2):
                    assert ends[z + 1] * self.grid[i + 1] * (b - a) <= a * one * one or ends[z] * self.grid[i] * a >= (b - a) * one * one
                self.walk(i, k, ends, tools, order)
                count += len(ends) // 2
            self.walk(i, len(self.credit) - 1, self.begin[i], tools, order)
            count += len(self.begin[i]) // 2
        # (c): numbers r = s t between a/(b - a) and 1; go upwards
        goal, at = Fraction(1), Fraction(a, b - a)
        cut = lambda v, x, y: [(max(v[z], x), min(v[z + 1], y)) for z in range(0, len(v), 2) if v[z] <= y and v[z + 1] >= x]
        while at < goal:
            best = at
            for i in range(self.n):
                want = at * one * one / self.grid[i]
                for j in {max(bisect(self.grid, want) - 1 - e, 0) for e in (0, 1)}:
                    if j >= self.n:
                        continue
                    for x, y in cut(self.begin[j], self.grid[i], self.grid[i + 1]):
                        for z, w in cut(self.begin[i], self.grid[j], self.grid[j + 1]):
                            if x * z <= at * one * one:
                                best = max(best, Fraction(y * w, one * one))
            assert best > at
            at = best
        return count


def finite_ends(table, file):
    """condition (d): the ends are read as words and tested pair by pair for whole ranges of cells"""
    have = [[] for _ in range(table.n)]
    lines = (FOLDER / file).read_text(encoding="ascii").splitlines()
    share_far = lambda v: v * table.q <= table.p or v * table.q >= table.q - table.p
    for line in lines:
        word, *rest = line.split()
        word = "" if word == "-" else word
        (a, b), (c, d) = count_matrix(word) if word else ((1, 0), (0, 1))
        levels, cuts = levels_of(word), []
        for k in range(1, len(word)):
            for point in range(levels[k][0] + 1, levels[k][0] + levels[k][1]):
                x, y = count_matrix(word, (k, point))
                cuts.append((sum(x), sum(y)))
        for part in rest[2:]:
            first, last = map(int, part.split("-"))
            s1, s2 = Fraction(table.grid[first], table.one), Fraction(table.grid[last + 1], table.one)
            for cut in cuts:
                u, v = ((s * cut[0] + cut[1]) / (s * (a + b) + c + d) for s in (s1, s2))
                assert share_far(u) and share_far(v) and (2 * u < 1) == (2 * v < 1)
            u, v = ((s * a + c) / (s * (a + b) + c + d) for s in (s1, s2))
            assert share_far(u) and share_far(v) and (2 * u < 1) == (2 * v < 1)
            for i in range(first, last + 1):
                insort(have[i], Fraction(a + b, c + d) * table.one)
    for i in range(table.n):
        ends, points = table.good[i][0], have[i]
        for z in range(0, len(ends), 2):
            inner = [ends[z]] + [x for x in points if ends[z] < x < ends[z + 1]] + [ends[z + 1]]
            for x, y in zip(inner, inner[1:]):              # between two neighbours every t is close to an end
                lo = [q for q in points if q <= x]
                hi = [q for q in points if q >= y]
                good_lo = lo[-1] * Fraction(51, 50) if lo else 0
                good_hi = hi[0] * Fraction(50, 51) if hi else float("inf")
                assert good_lo >= y or good_hi <= x or good_hi <= good_lo
    return len(lines)


# ---------------------------------------------------------------------------------------------------------- d.

def part_d():
    data = json.loads((FOLDER / "examples.json").read_text(encoding="ascii"))
    for ex in data["examples"]:
        strip = strip_of(ex["left"], ex["right"])
        s, masks = order_masks(strip)
        total, before = ideals(masks)
        n = len(masks)
        shares = sorted((Fraction(min(q, total - q), total) for q in (before(u, v) for u in range(s) for v in range(s, n) if not (masks[u] >> v | masks[v] >> u) & 1)), reverse=True)
        assert shares[0] == Fraction(ex["value"]), ex["value"]
        print("d. %-22s %4d elements, %d-digit number of linear extensions, next pair %.4f" % (ex["value"], n, len(str(total)), shares[1]))


# ---------------------------------------------------------------------------------------------------------- e.

def fits(p, e, f):
    """the rule of Section 8 as a list of forbidden patterns"""
    if not 1 <= f <= 10:
        return False
    if f == 2 and not (e == 10 or (e % 2 == 1 and e > 1)):
        return False
    if f == 10 and not (e == 1 and 2 <= p <= 8):
        return False
    if f == 9 and (e in (9, 10) or (e == 1 and p in (1, 9))):
        return False
    if f == 8 and e in (9, 10):
        return False
    return e % 2 == 1 or (p == 1) != (f == 1)


def part_e():
    def extreme(p, e, largest):
        entries = []
        for _ in range(40):
            options = [f for f in range(1, 11) if fits(p, e, f)]
            f = options[0] if largest else options[-1]
            entries.append(f)
            p, e, largest = e, f, not largest
        value = 0.5
        for f in reversed(entries):
            value = 1 / (f + value)
        return value

    memo, eta, pieces, todo = {}, 1e-5, [], [((2, 1), 0.0, 1.0, 1.0, 1.0)]
    while todo:
        key, a, b, c, d = todo.pop()
        if key not in memo:
            memo[key] = (extreme(key[0], key[1], False), extreme(key[0], key[1], True))
        u, v = ((a * t + b) / (c * t + d) for t in memo[key])
        if abs(u - v) < eta:
            pieces.append((min(u, v), max(u, v)))
            continue
        for f in range(1, 11):
            if fits(key[0], key[1], f):
                todo.append(((key[1], f), b, a + b * f, d, c + d * f))
    pieces.sort()
    gaps = sorted(((pieces[i + 1][0] - pieces[i][1], i) for i in range(len(pieces) - 1)), reverse=True)
    assert gaps[-1][0] > 0
    taken, worst = [], 9.9
    for length, i in gaps:
        if length <= eta:
            break
        insort(taken, i)
        k = bisect(taken, i) - 1
        left = pieces[taken[k - 1] + 1][0] if k else pieces[0][0]
        right = pieces[taken[k + 1]][1] if k + 1 < len(taken) else pieces[-1][1]
        worst = min(worst, (pieces[i][1] - left) / length, (right - pieces[i + 1][0]) / length)
    assert worst > 1.07 and gaps[0][0] < 0.206
    print("e. %d gaps of K longer than %g, smallest quotient of a bridge and its gap %.4f" % (len(taken), eta, worst))


def main():
    name = "cover_41_100.txt.gz" if "full" in sys.argv[1:] else "cover_5_12.txt.gz"
    table, dense = Table(name), Table("cover_79_200.txt.gz")
    part_a(table.pieces + dense.pieces)
    count = table.run()
    print("b. covering for %d/%d: %d words, %d cells, %d intervals walked through" % (table.p, table.q, len(table.pieces), table.n, count))
    count = dense.run()
    print("c. covering for %d/%d: %d words, %d cells, %d intervals walked through, %d finite ends" % (dense.p, dense.q, len(dense.pieces), dense.n, count, finite_ends(dense, "ends_79_200.txt")))
    part_d()
    part_e()
    print("CONFIRMED")


if __name__ == "__main__":
    main()
