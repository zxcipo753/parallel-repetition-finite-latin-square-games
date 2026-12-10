#!/usr/bin/env python3
"""Finite certificates for parallel repetition on Latin squares (Python 3.8+)."""

import ast
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, prod
from os import replace
from pathlib import Path
from random import Random
from tempfile import NamedTemporaryFile
from typing import NamedTuple


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def table(rows):
    return tuple(tuple(int(x) for x in row) for row in rows)


LOOPS = {
    "L5": table(["01234", "10342", "23401", "34120", "42013"]),
    "L6": table(["012345", "123450", "235104", "340521", "451032", "504213"]),
    "L7": table(["0123456", "1430625", "2561304", "3605142", "4056213", "5342061", "6214530"]),
    "L8": table(["01234567", "10752643", "25043176", "32516704", "43167052", "56371420", "67420315", "74605231"]),
}


def extension(base, fiber):
    def multiply(x, y):
        a, u = divmod(x, fiber)
        b, v = divmod(y, fiber)
        if base == 2 and a == b == 1:
            v = -v
        if base == 3 and a == b == 1:
            v += 1
        return fiber * ((a + b) % base) + (u + v) % fiber
    size = base * fiber
    return tuple(tuple(multiply(x, y) for y in range(size)) for x in range(size))


LOOPS["L6/C2"] = extension(2, 3)
LOOPS["L6/C3"] = extension(3, 2)


def partitions(n):
    def extend(labels):
        if len(labels) == n:
            yield labels
            return
        for label in range(max(labels) + 2):
            yield from extend(labels + (label,))
    yield from extend((0,))


def quotient(q, labels):
    size = len(set(labels))
    out = [[None] * size for _ in range(size)]
    for x, y in product(range(len(q)), repeat=2):
        row, col, value = labels[x], labels[y], labels[q[x][y]]
        if out[row][col] is not None and out[row][col] != value:
            return None
        out[row][col] = value
    return out


def assoc_witness(q):
    return next(((a, b, c) for a, b, c in product(range(len(q)), repeat=3)
                 if q[q[a][b]][c] != q[a][q[b][c]]), None)


def quadrangle(q):
    seen = {}
    for a, b in permutations(range(len(q)), 2):
        for c, d in permutations(range(len(q)), 2):
            key = (q[a][c], q[a][d], q[b][c])
            if key in seen:
                aa, bb, cc, dd = seen[key]
                if q[bb][dd] != q[b][d]:
                    return (aa, bb, cc, dd), (a, b, c, d)
            else:
                seen[key] = (a, b, c, d)
    return None


def small_isotopy_classes():
    def reduced_tables(m):
        rows = [tuple(range(m))]
        columns = [{j} for j in range(m)]
        def complete():
            i = len(rows)
            if i == m:
                yield tuple(rows)
                return
            for tail in permutations(x for x in range(m) if x != i):
                row = (i,) + tail
                if any(x in seen for x, seen in zip(row, columns)):
                    continue
                for x, seen in zip(row, columns):
                    seen.add(x)
                rows.append(row)
                yield from complete()
                rows.pop()
                for x, seen in zip(row, columns):
                    seen.remove(x)
        yield from complete()

    def reduced_isotopes(q):
        m = len(q)
        out = set()
        for first_row, columns in product(range(m), permutations(range(m))):
            label = {q[first_row][c]: j for j, c in enumerate(columns)}
            rows = sorted(range(m), key=lambda r: label[q[r][columns[0]]])
            out.add(tuple(tuple(label[q[r][c]] for c in columns) for r in rows))
        return out

    result = {}
    for m in range(1, 6):
        cyclic = tuple(tuple((x + y) % m for y in range(m)) for x in range(m))
        classes = [reduced_isotopes(cyclic)]
        if m == 4:
            classes.append(reduced_isotopes(tuple(tuple(x ^ y for y in range(4)) for x in range(4))))
        if m == 5:
            classes.append(reduced_isotopes(LOOPS["L5"]))
        all_tables = set(reduced_tables(m))
        check(set.union(*classes) == all_tables and sum(map(len, classes)) == len(all_tables),
              "isotopy classes fail to partition the reduced squares")
        result[str(m)] = list(map(len, classes))
        print("Order", m, "reduced-square isotopy class sizes", result[str(m)])
    return result


def algebra_tests():
    result = {}
    for name, q in LOOPS.items():
        m = len(q)
        labels = tuple(range(m))
        check(all(sorted(line) == list(labels) for line in (*q, *zip(*q))), name + " Latin")
        check(q[0] == labels and tuple(row[0] for row in q) == labels, name + " identity")
        w, quads = assoc_witness(q), quadrangle(q)
        check(w is not None and quads is not None, name + " failed to rule out group isotopy")
        all_quotients, abelian = [], []
        for p in partitions(m):
            qt = quotient(q, p)
            if qt is None:
                continue
            all_quotients.append(p)
            check(len(set(Counter(p).values())) == 1, name + " unequal congruence classes")
            if not assoc_witness(qt) and all(qt[a][b] == qt[b][a]
                                             for a, b in product(range(len(qt)), repeat=2)):
                abelian.append(p)
        factor = max(abelian, key=lambda p: len(set(p)))
        expected = 2 if name.endswith("C2") else 3 if name.endswith("C3") else 1
        check(factor == tuple(x // (m // expected) for x in labels), name + " abelian quotient")
        check(all(all(p[x] == p[y] for x, y in product(labels, repeat=2) if factor[x] == factor[y])
                  for p in abelian), name + " quotient does not dominate")
        if expected > 1:
            check(quotient(q, factor) == [[(a + b) % expected for b in range(expected)]
                                          for a in range(expected)], name + " cyclic labels")
            k = m // expected
            check(all(q[x][y] == (x + y) % k for x, y in product(range(k), repeat=2)),
                  name + " kernel quotient counterexample")
        if name == "L5":
            check(len(all_quotients) == 2, "order-five normal subloops")
        a, b, c = w
        result[name] = {"order": m, "abelian_quotient_order": expected,
                        "congruences": len(all_quotients), "associativity_witness": list(w),
                        "two_products": [q[q[a][b]][c], q[a][q[b][c]]]}
        print(name, "assoc", w, (q[q[a][b]][c], q[a][q[b][c]]), "quadrangles", quads,
              "congruences", len(all_quotients), "abelian quotient order", expected)
    for m in (5, 6, 7, 8):
        check(quadrangle([[(a + b) % m for b in range(m)] for a in range(m)]) is None,
              "quadrangle cyclic control")
    perms = list(permutations(range(3)))
    sym = [[perms.index(tuple(a[b[j]] for j in range(3))) for b in perms] for a in perms]
    check(quadrangle(sym) is None, "quadrangle nonabelian group control")
    five = LOOPS["L5"]
    direct = [[5 * ((x // 5 + y // 5) % 2) + five[x % 5][y % 5]
               for y in range(10)] for x in range(10)]
    check(all(direct[x - x % 5][x % 5] == x for x in range(10)), "C2 x L5 factorization")
    check(quotient(direct, tuple(x // 5 for x in range(10))) == [[0, 1], [1, 0]],
          "direct product quotient")
    check(all(direct[x][y] == five[x][y] for x, y in product(range(5), repeat=2)),
          "direct product kernel")
    print("C2 x L5 factors and its C2 quotient checked.")
    return result


def orbits_on_pairs(q):
    m = len(q)
    unseen = set(product(range(m), repeat=2))
    orbits = []
    while unseen:
        seed = min(unseen)
        parts, queue = {seed}, [seed]
        for a, b in queue:
            for row in q:
                pair = row[a], row[b]
                if pair not in parts:
                    parts.add(pair)
                    queue.append(pair)
        unseen -= parts
        orbits.append(sorted(m * a + b for a, b in parts))
    return orbits


def positive_definite(a):
    """Sylvester's criterion by fraction-free symmetric elimination."""
    size = len(a)
    previous = 1
    for k in range(size):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, size):
            for j in range(i, size):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                value, rem = divmod(numerator, previous)
                check(rem == 0, "nonexact Bareiss division")
                a[i][j] = a[j][i] = value
        previous = pivot
    return True


def gap_certificate(q):
    """Certify b I + P - M* M positive definite, hence lambda_squared < b."""
    m = len(q)
    n = m * m
    orbits = orbits_on_pairs(q)
    mult = [[0] * n for _ in range(n)]
    for row in q:
        for a, b in product(range(m), repeat=2):
            mult[m * a + b][m * row[a] + row[b]] += 1
    gram = [[sum(mult[t][i] * mult[t][j] for t in range(n))
             for j in range(n)] for i in range(n)]
    for bound in map(F, ("1/4", "1/2", "3/4", "7/8", "15/16", "31/32", "63/64", "127/128")):
        den = bound.denominator * n
        for block in orbits:
            den = den * len(block) // gcd(den, len(block))
        mat = [[-(den // n) * el for el in row] for row in gram]
        for block in orbits:
            for i in block:
                mat[i][i] += den * bound.numerator // bound.denominator
                for j in block:
                    mat[i][j] += den // len(block)
        if positive_definite(mat):
            return bound, list(map(len, orbits))
    raise RuntimeError("increase precision of spectral certificate")


class Power:
    def __init__(self, q, r, quotient_order=1):
        self.q, self.r, self.m, self.a = q, r, len(q), quotient_order
        self.words = list(product(range(self.m), repeat=r))
        self.size = len(self.words)
        numbers = {word: i for i, word in enumerate(self.words)}
        self.rows = [[numbers[tuple(q[a][b] for a, b in zip(x, y))] for y in self.words]
                     for x in self.words]
        self.fibers = []
        for j in range(r):
            grouped = defaultdict(list)
            for k, w in enumerate(self.words):
                grouped[w[:j] + w[j + 1:]].append(k)
            self.fibers.append(list(grouped.values()))

    def corr_sum(self, f, g, h):
        """Unnormalized Latin trilinear form, conjugate-linear in the last slot."""
        conjugate_h = [v.conjugate() for v in h]
        total = 0
        for a, row in enumerate(self.rows):
            if f[a]:
                total += f[a] * sum(g[b] * conjugate_h[c] for b, c in enumerate(row))
        return total

    def project(self, values, modes):
        """Return m^r times the tensor projection. -1 means fiberwise mean zero."""
        m = self.m
        v = list(values)
        for mode, fibers in zip(modes, self.fibers):
            new = [0] * self.size
            for ids in fibers:
                if mode == -1:
                    width = m // self.a
                    for offset in range(0, m, width):
                        piece = ids[offset:offset + width]
                        sub = self.a * sum(v[k] for k in piece)
                        for k in piece:
                            new[k] = m * v[k] - sub
                else:
                    check(mode == 0 or (self.a == 2 and mode == 1), "scalar phase must be real")
                    signs = [1 if mode == 0 or k < m // 2 else -1 for k in range(m)]
                    coef = sum(sign * v[k] for sign, k in zip(signs, ids))
                    for sign, k in zip(signs, ids):
                        new[k] = sign * coef
            v = new
        return v


class Eisenstein(NamedTuple):
    """The complex number a+b*omega, where omega^2=-1-omega, in exact integers."""
    a: int
    b: int = 0

    def __add__(self, other):
        if isinstance(other, int):
            return Eisenstein(self.a + other, self.b)
        return Eisenstein(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __mul__(self, other):
        return Eisenstein(self.a * other.a - self.b * other.b,
                          self.a * other.b + self.b * other.a - self.b * other.b)

    def conjugate(self):
        return Eisenstein(self.a - self.b, -self.b)


def complex_character_tests():
    roots = (Eisenstein(1), Eisenstein(0, 1), Eisenstein(-1, -1))
    cyclic = table(["012", "120", "201"])
    results = {}
    for name, q in (("C3", cyclic), ("L6/C3", LOOPS["L6/C3"])):
        power = Power(q, 1, 3)
        width = len(q) // 3
        characters = [[roots[(k * (x // width)) % 3] for x in range(len(q))] for k in range(3)]
        sums = {(a, b, c): power.corr_sum(characters[a], characters[b], characters[c])
                for a, b, c in product(range(3), repeat=3)}
        mass = len(q) ** 2
        for (a, b, c), value in sums.items():
            check(value == Eisenstein(mass if a == b == c else 0), name + " complex character matching")
        matched, conjugate_third = sums[1, 1, 1], sums[1, 1, 2]
        check(matched == Eisenstein(mass) and conjugate_third == Eisenstein(0),
              name + " conjugation of the third factor")
        results[name] = {"Lambda(omega,omega,omega)": str(F(matched.a, mass)),
                         "Lambda(omega,omega,bar_omega)": str(F(conjugate_third.a, mass)),
                         "character_triples": len(sums)}
    print("Exact C3 characters on both tables: matched correlation 1, conjugate third character 0.")
    return results


def nonsymmetric_row_average():
    rows = LOOPS["L5"]
    inverse_rows = [tuple(row.index(i) for i in range(5)) for row in rows]
    contrast = (1, 0, 0, 0, -1)
    def entry(permutations):
        return F(sum(contrast[row[0]] * contrast[row[2]] for row in permutations), len(permutations))
    forward, adjoint = entry(rows), entry(inverse_rows)
    check((forward, adjoint) == (F(-1, 5), F(0)), "L5 row-average witness")
    return {"M_entry_0_2": str(forward), "adjoint_entry_0_2": str(adjoint)}


def spectral_tests(bounds):
    rng = Random(180742)
    for name in ("L5", "L6", "L6/C2", "L6/C3"):
        q = LOOPS[name]
        a = 2 if name.endswith("C2") else 3 if name.endswith("C3") else 1
        b = bounds[name]
        for r in (1, 2, 3):
            pw = Power(q, r, a)
            n = pw.size
            for test in range(5):
                inputs = [[rng.randint(-4, 4) for _ in pw.words] for _ in range(3)]
                if test == 0 and r > 1:
                    inputs[2] = [int(w[0] == w[-1]) * (1 + sum(w)) for w in pw.words]
                f, g, h = (pw.project(v, (-1,) * r) for v in inputs)
                nf, ng, nh = (F(sum(s * s for s in v), n) for v in (f, g, h))
                row_sums = [sum(g[y] * h[z] for y, z in enumerate(row)) for row in pw.rows]
                second = F(sum(v * v for v in row_sums), n ** 3)
                corr = F(sum(u * v for u, v in zip(f, row_sums)), n ** 2)
                check(corr ** 2 <= nf * second, name + " conditional Cauchy")
                check(second ** 2 <= ((1 + b) / 2) ** r * (ng * nh) ** 2, name + " twirling bound")
                check(corr ** 4 <= ((1 + b) / 2) ** r * (nf * ng * nh) ** 2, name + " block contraction")
        print(name, "15 spectral tests to tensor degree 3")


def block_tests(name, a):
    rng = Random(4137)
    q = LOOPS[name]
    pw = Power(q, 2, a)
    n = pw.size
    modes = list(product(tuple(range(a)) + (-1,), repeat=2))
    checked = 0
    for test in range(7):
        values = [[rng.randrange(-2, 4) for _ in pw.words] for _ in range(3)]
        if test == 0:
            values[0] = [int(x == y) for x, y in pw.words]
        projected = [{key: pw.project(v, key) for key in modes} for v in values]
        for v, parts in zip(values, projected):
            check(all(sum(parts[k][j] for k in modes) == n * v[j] for j in range(n)), "block partition")
            check(sum(t * t for u in parts.values() for t in u) == n * n * sum(t * t for t in v),
                  "block Parseval")
        f, g, h = projected
        diagonal = sum(pw.corr_sum(f[k], g[k], h[k]) for k in modes)
        check(diagonal == n ** 3 * pw.corr_sum(*values), "diagonal trilinear identity")
        if test == 0:
            for s, t, u in product(modes, repeat=3):
                if not s == t == u:
                    check(pw.corr_sum(f[s], g[t], h[u]) == 0, "off-diagonal block survives")
                    checked += 1
    print(name, "block decompositions 7, cross blocks checked", checked)
    return checked


def cyclic_guess_value(q):
    """Optimize two binary strategies exhaustively and best-respond at each z."""
    m = len(q)
    binary_functions = list(product((0, 1), repeat=m))
    best = 0
    for alice, bob in product(binary_functions, repeat=2):
        gains = [[0, 0] for _ in range(m)]
        for x, y in product(range(m), repeat=2):
            z = q[x][y]
            if alice[x] == int(y < m // 2) and bob[y] == int(z < m // 2):
                gains[z][int(x < m // 2)] += 1
        best = max(best, sum(max(row) for row in gains))
    return F(best, m * m)


def factor_tests(name, a):
    q = LOOPS[name]
    m = len(q)
    pw = Power(q, 2, a)
    n = pw.size
    keys = list(product(tuple(range(a)) + (-1,), repeat=2))
    rng = Random(8653)
    # Each slice is a subprobability vector given by an event and a binary answer.
    slices = {j: {} for j in range(3)}
    for j, t in product(range(3), range(m)):
        tagged = []
        for x, y in pw.words:
            if j == 0:
                tag = int(x < m // 2)
                if a == 2:
                    tag ^= int(y >= m // 2)
                if x == t and y == (t + 1) % m:
                    tag = -1
            else:
                tag = rng.choice((-1, 0, 0, 1, 1))
            tagged.append(tag)
        for color in range(2):
            slices[j][t, color] = [int(v == color) for v in tagged]
    tau = F(1, 4)
    heavy = set()
    energy = F(0)
    for f in slices[0].values():
        energy += F(sum(f), n)
        for k in keys:
            proj = pw.project(f, k)
            if F(sum(v * v for v in proj), n ** 3) > tau ** 2:
                heavy.add(k)
    check(energy <= m and len(heavy) * tau ** 2 <= m, "simultaneous color budget")
    coords = sorted({j for k in heavy for j, v in enumerate(k) if v == -1})
    chars = {tuple(int(v == 1) for v in k) for k in heavy} - {(0, 0)}
    def record(w):
        return tuple(w[j] for j in coords) + tuple(sum(v * (x // (m // a)) for v, x in zip(c, w)) % a
                                                   for c in sorted(chars))
    records = [record(w) for w in pw.words]
    groups = defaultdict(list)
    for i, rec in enumerate(records):
        groups[rec].append(i)
    # Scale the conditional means by a common denominator to use integer trilinear sums.
    sizes = {len(group) for group in groups.values()}
    check(len(sizes) == 1, "full factor cells should have equal mass")
    scale = sizes.pop()
    model = {j: {} for j in range(3)}
    for j in range(3):
        for key, values in slices[j].items():
            sums = {r: sum(values[i] for i in ids) for r, ids in groups.items()}
            model[j][key] = [sums[r] for r in records]
    actual_total = actual_loss = modeled_total = modeled_loss = 0
    maximum_error = F(0)
    game_value = cyclic_guess_value(q)
    for x, y in product(range(m), repeat=2):
        questions = (x, y, q[x][y])
        for colors in product(range(2), repeat=3):
            fns = [slices[j][t, color] for j, (t, color) in enumerate(zip(questions, colors))]
            probs = [model[j][t, color] for j, (t, color) in enumerate(zip(questions, colors))]
            actual = pw.corr_sum(*fns)
            approx = pw.corr_sum(*probs)
            error = F(abs(scale ** 3 * actual - approx), n ** 2 * scale ** 3)
            maximum_error = max(maximum_error, error)
            check(error <= tau, "omitted block error")
            required = (int(y < m // 2), int(q[x][y] < m // 2), int(x < m // 2))
            loses = colors != required
            actual_total += actual
            modeled_total += approx
            actual_loss += actual * loses
            modeled_loss += approx * loses
    denom = n ** 2 * m ** 2
    for actual, approx in ((actual_total, modeled_total), (actual_loss, modeled_loss)):
        check(abs(F(actual, denom) - F(approx, denom * scale ** 3)) <= 8 * tau, "event and loss counts")
    # The parent is trivial here. Compute the exact energy, and normalize the fine colors.
    energy_change = F(0)
    means = []
    for j in range(3):
        densities = [F(model[j][t, 0][i] + model[j][t, 1][i], scale)
                     for t, i in product(range(m), range(n))]
        mean = sum(densities) / len(densities)
        energy_change += sum((x - mean) ** 2 for x in densities) / len(densities)
        means.append(mean)
    pi = prod(means)
    local_loss = F(0)
    difference = F(0)
    weighted_event = weighted_loss = F(0)
    # Public residual records are sampled independently of the one-round tuple.
    record_triples = Counter((records[i], records[j], records[k]) for i, row in enumerate(pw.rows)
                             for j, k in enumerate(row))
    for x, y in product(range(m), repeat=2):
        for recs, count in record_triples.items():
            coin_weight = F(count, denom)
            d, prob_one = [], []
            for j, (t, rec) in enumerate(zip((x, y, q[x][y]), recs)):
                i = groups[rec][0]
                v0, v1 = (model[j][t, color][i] for color in range(2))
                d.append(F(v0 + v1, scale))
                prob_one.append(F(v1, v0 + v1) if v0 + v1 else F(0))
            required = (int(y < m // 2), int(q[x][y] < m // 2), int(x < m // 2))
            loss = 1 - prod(p if bit else 1 - p for bit, p in zip(required, prob_one))
            local_loss += coin_weight * loss
            difference += coin_weight * abs(prod(d) - pi)
            weighted_event += coin_weight * prod(d)
            weighted_loss += coin_weight * prod(d) * loss
    check(weighted_event == F(modeled_total, denom * scale ** 3), "event normalization identity")
    check(weighted_loss == F(modeled_loss, denom * scale ** 3), "loss normalization identity")
    check(local_loss >= 1 - game_value, "simulated strategy beats the one-round game")
    check(difference ** 2 <= 3 * energy_change, "density replacement bound")
    check(weighted_loss >= (1 - game_value) * pi - difference, "energy-weighted loss")
    check(maximum_error > 0 and len(groups) < n, "approximation test accidentally exact or saturated")
    print(name, "projected colored cells", 8 * m * m, "raw", coords, "character masks", sorted(chars),
          "max error", maximum_error, "actual event", F(actual_total, denom), "game value", game_value)
    return {"one_round_value": str(game_value), "comparisons": 8 * m * m,
            "max_color_error": str(maximum_error)}


def six_bit_aggregate_errors():
    """Compare event and loss masses on a binary Latin table with an old raw bit and parity."""
    size = 64
    words = range(size)
    tau = F(1, 20)
    rng = Random(7111)
    events = [[int(rng.randrange(5) > 0) for w in words] for j in range(3)]
    answers = [[rng.randrange(2) for w in words] for j in range(3)]

    def parity(mask):
        return bin(mask).count("1") % 2

    for w in words:
        target, rest = w % 2, w // 2
        events[0][w] = int((not target or not (rest & 1)) and rest != 19 - target)
        answers[0][w] = target ^ parity(rest & 12)
    heavy = set()
    for target, color in product(range(2), repeat=2):
        indices = [r for r in range(32)
                   if events[0][2 * r + target] and answers[0][2 * r + target] == color]
        for mask in range(1, 32):
            coefficient = F(sum((-1) ** parity(mask & r) for r in indices), 32)
            if abs(coefficient) > tau:
                heavy.add(mask)
    masks = sorted(heavy)
    old = [((w >> 1) & 1, parity(w & 37)) for w in words]
    fine = [(old[w], w % 2, tuple(parity((w // 2) & mask) for mask in masks)) for w in words]

    def color_masses(record):
        cells = defaultdict(list)
        for w, cell in enumerate(record):
            cells[cell].append(w)
        masses = []
        for j in range(3):
            by_cell = {cell: tuple(F(sum(events[j][w] for w in members if answers[j][w] == color),
                                      len(members)) for color in range(2))
                       for cell, members in cells.items()}
            masses.append([by_cell[cell] for cell in record])
        return masses

    coarse_colors, fine_colors = color_masses(old), color_masses(fine)
    coarse_d = [[sum(pair) for pair in row] for row in coarse_colors]
    fine_d = [[sum(pair) for pair in row] for row in fine_colors]
    delta = sum((fine_d[j][w] - coarse_d[j][w]) ** 2 for j in range(3) for w in words) / size
    check(delta == sum(fine_d[j][w] ** 2 - coarse_d[j][w] ** 2
                       for j in range(3) for w in words) / size, "six-bit energy increment")

    outcomes = list(product(range(2), repeat=3))
    gap = 1 - cyclic_guess_value(table(["01", "10"]))
    # Complementing every guess changes "the next bit is below one" into "the next bit is one".
    actual, projected = Counter(), Counter()
    cell_count, cell_loss = Counter(), Counter()
    totals = Counter()
    for x, y in product(words, repeat=2):
        triple = (x, y, x ^ y)
        target = tuple(w & 1 for w in triple)
        goal = (target[1], target[2], target[0])
        chosen = tuple(answers[j][w] for j, w in enumerate(triple))
        inside = prod(events[j][w] for j, w in enumerate(triple))
        densities = [fine_d[j][w] for j, w in enumerate(triple)]
        fine_product = prod(densities)
        coarse_product = prod(coarse_d[j][w] for j, w in enumerate(triple))
        answer_kernels = []
        for j, w in enumerate(triple):
            pair = fine_colors[j][w]
            d = densities[j]
            kernel = tuple(p / d for p in pair) if d else (F(1), F(0))
            check(sum(kernel) == 1 and tuple(d * v for v in kernel) == pair,
                  "six-bit answer normalization on a fine cell")
            answer_kernels.append(kernel)
        loss = 1 - prod(kernel[bit] for kernel, bit in zip(answer_kernels, goal))
        cell = tuple(old[w] for w in triple)
        cell_count[cell] += 1
        cell_loss[cell] += loss
        actual[target, chosen] += inside
        for color in outcomes:
            projected[target, color] += prod(fine_colors[j][w][color[j]] for j, w in enumerate(triple))
        totals["event"] += inside
        totals["loss"] += inside * (chosen != goal)
        totals["fine"] += fine_product
        totals["fine_loss"] += fine_product * loss
        totals["coarse"] += coarse_product
        totals["coarse_loss"] += coarse_product * loss
        totals["replacement"] += abs(fine_product - coarse_product)
    check(len(cell_count) == 16 and all(cell_loss[c] >= count * gap for c, count in cell_count.items()),
          "six-bit old-cell loss")
    atom_count = size ** 2
    worst = max(abs(actual[k] - projected[k]) for k in projected) / (size // 2) ** 2
    event_error = abs(totals["event"] - totals["fine"]) / atom_count
    loss_error = abs(totals["loss"] - totals["fine_loss"]) / atom_count
    cap = len(outcomes) * tau
    check(0 < worst <= tau and 0 < min(event_error, loss_error)
          and max(event_error, loss_error) <= len(outcomes) * worst <= cap < 1, "six-bit aggregate errors")
    check((worst, event_error, loss_error, cap) == (F(9, 4096), F(5, 16384), F(1, 2048), F(2, 5)),
          "six-bit exact regression values")
    check((totals["replacement"] / atom_count) ** 2 <= 3 * delta, "six-bit density replacement")
    check(totals["coarse_loss"] >= gap * totals["coarse"], "six-bit weighted coarse loss")
    print("Six bits:", len(cell_count), "old cells, D*tau", cap, "event error", event_error,
          "loss error", loss_error)
    return {"old_joint_cells": len(cell_count), "answer_triples": len(outcomes), "tau": str(tau),
            "D_times_tau": str(cap), "max_color_error": str(worst),
            "event_error": str(event_error), "loss_error": str(loss_error)}


def restriction_tests(name):
    q = LOOPS[name]
    m = len(q)
    pw = Power(q, 2)
    n = pw.size
    a, b = F(1, m), F(m // 2, m)
    fx, fy = b * b * a * (1 - a), a * a * b * (1 - b)
    tau = (fx + fy) / 2
    check(fy < tau < fx and tau < b * (1 - b), "new influence after restriction")
    f = [int(x == 0 and y < m // 2) for x, y in pw.words]
    def mass(key):
        return F(sum(x * x for x in pw.project(f, key)), n ** 3)
    check(mass((-1, 0)) == fx and mass((0, -1)) == fy, "one-step influence masks")
    for d in (1, 2, 3):
        for axis in range(2):
            parent = gain = F(0)
            for k in product((0, -1), repeat=2):
                r = k.count(-1)
                parent += max(d - r, 0) * mass(k)
                if r <= d and k[axis] == -1:
                    gain += mass(k)
            expected_child = F(0)
            for t in range(m):
                leaf = [f[i] for i, w in enumerate(pw.words) if w[axis] == t]
                mean = F(sum(leaf), m)
                var = sum((x - mean) ** 2 for x in leaf) / m
                expected_child += (d * mean ** 2 + max(d - 1, 0) * var) / m
            check(expected_child - parent == gain, "truncated energy martingale")
    equality = [int(x == y) for x, y in pw.words]
    check(all(sum(t * t for t in pw.project(equality, k)) == 0 for k in ((-1, 0), (0, -1))),
          "singleton density increment for equality")
    check(any(pw.project(equality, (-1, -1))), "equality must have degree-two mass")
    # A full event with a nonconstant answer, and a proper event on another coordinate.
    old_d = F(sum(int(x == 0) for x, y in pw.words), n)
    for t in range(m):
        check(F(sum(x == 0 for x, y in pw.words if y == t), m) == old_d, "answer-only conditioning")
    # An easy coordinate for a genuine imperfect game forces a positive density change.
    gap = F(1, m)
    delta = 1 - gap
    accepted = sum(y != 0 for x, y in product(range(m), repeat=2))
    check(F(accepted, n) == delta, "adversarial product event")
    check(gap * (1 - gap) == (gap * delta ** 2 + delta * (1 - delta) ** 2), "event energy increment")
    # Biased Latin law. X and Y are uniform, coupled with probability 1/2.
    u = [1, -1] + [0] * (m - 2)
    weights = {(x, y): 1 + m * int(x == y) for x, y in product(range(m), repeat=2)}
    cov = F(sum(w * u[x] * u[y] for (x, y), w in weights.items()), 2 * m * m)
    check(cov == F(1, m), "weighted Latin covariance")
    # Direct two-copy expansion checks the signs of the closed form. At length 2
    # the imaginary part of the numerator is t*(u1+u2).
    t = F(1, 2)
    direct = sum(w * v * t * t * (u[x] + u[xx]) * (u[y] + u[yy])
                 for (x, y), w in weights.items() for (xx, yy), v in weights.items())
    direct /= (2 * m * m) ** 2 * (1 + t * t) ** 2
    check(direct == ((1 + t * t * cov) ** 2 - (1 - t * t * cov) ** 2) / (2 * (1 + t * t) ** 2),
          "oscillatory function correlation")
    for s in (2, 4, 8, 16):
        t, length = F(1, s), s ** 2
        corr = ((1 + t * t * cov) ** length - (1 - t * t * cov) ** length) / (2 * (1 + t * t) ** length)
        check(corr > cov / 3, "dimension-independent correlation")
    print(name, "restriction identities, variance counterexamples and biased-law correlations checked")


def long_irregular_path():
    for n in range(3, 12):
        words = list(product((0, 1), repeat=n))
        values = [next((i for i, b in enumerate(w) if b), n) % 2 for w in words]
        heavy = []
        for j in range(n):
            signed = sum((1 if w[j] else -1) * value for w, value in zip(words, values))
            if F(signed, 2 ** n) ** 2 > F(1, 16):
                heavy.append(j)
        check(heavy == [0], "long path has an unexpected initial heavy coordinate")
    print("Alternating decision-list example checked at nine tail lengths.")


def reserve_tests():
    # Homomorphisms from C4 to C4 x C2, encoded by the image of its generator.
    coeffs = [(1, 0), (0, 1), (2, 0), (3, 1), (1, 1), (0, 0)] * 4
    add = lambda x, y: ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2)
    neg = lambda x: ((-x[0]) % 4, (-x[1]) % 2)
    total = 0
    for budget in (0, 1, 2, 3):
        free = set(range(len(coeffs))) - {1}
        reserves = []
        for _ in range(budget + 1):
            sums = {(0, 0): ()}
            chosen = set()
            for j in sorted(free):
                if neg(coeffs[j]) in sums:
                    continue
                added = {add(z, coeffs[j]): path + (j,) for z, path in sums.items()}
                sums.update(added)
                chosen.add(j)
            check(8 * 3 ** len(chosen) >= 4 ** len(chosen), "zero-sum-free bound")
            reserves.append((chosen, sums))
            free -= chosen
        check(free, "reserve test lacks surviving coordinates")
        for i in free:
            for bad in combinations(set(range(len(coeffs))) - {1, i}, budget):
                chosen, sums = next((c, s) for c, s in reserves if c.isdisjoint(bad))
                patch = sums[neg(coeffs[i])]
                check(not(set(patch) & set(bad)) and i not in patch, "protected diagonal")
                acc = coeffs[i]
                for j in patch:
                    acc = add(acc, coeffs[j])
                check(acc == (0, 0), "diagonal sum")
                total += 1
    print("Robust diagonal sections, target/forbidden-set cases", total)
    return total


def sampler_test(name, a):
    q = LOOPS[name]
    m = len(q)
    label = lambda x: x // (m // a)
    # Positions 0 (target), 1 (raw), 2 and 3 (new quotient labels).
    # Old record is the sum over all four positions in each player's word.
    outcomes = [(x, y, q[x][y]) for x, y in product(range(m), repeat=2)]
    seeds = Counter()
    for raw, two, three in product(outcomes, repeat=3):
        p2, p3 = tuple(map(label, two)), tuple(map(label, three))
        old = tuple((label(v) + b + c) % a for v, b, c in zip(raw, p2, p3))
        seeds[old, raw, p2, p3] += 1
    cells = Counter()
    for (old, raw, p2, p3), count in seeds.items():
        cells[old] += count
    check(len(cells) == a * a and len(set(cells.values())) == 1, "old record not uniform")
    counts_by_old = Counter()
    wins_by_old = Counter()
    value = cyclic_guess_value(q)
    for question in outcomes:
        t = tuple(map(label, question))
        actual, model, unshifted = Counter(), Counter(), Counter()
        for (old, raw, p2, p3), count in seeds.items():
            true_old = tuple((b + c) % a for b, c in zip(old, t))
            actual[true_old, raw, p2, p3] += count
            shifted = tuple((b - c) % a for b, c in zip(p2, t))
            model[old, raw, shifted, p3] += count
            unshifted[old, raw, p2, p3] += count
        check(actual == model, name + " target-dependent conditional sampler")
        if any(t):
            check(actual != unshifted, "wrong sampler should fail")
        required = tuple(int(question[(j + 1) % 3] < m // 2) for j in range(3))
        for (old, raw, p2, p3), mass in actual.items():
            answers = tuple((question[j] + raw[j] + p2[j] + old[j] * p3[j]) % 2 for j in range(3))
            counts_by_old[old] += mass
            if answers == required:
                wins_by_old[old] += mass
    check(all(F(wins_by_old[old], count) <= value for old, count in counts_by_old.items()),
          "cyclic guessing strategy beats base value on an old cell")
    # The game 'Alice guesses the quotient of Y' changes value on public reveal.
    for x in range(m):
        counts = Counter(label(y) for y in range(m))
        check(F(max(counts.values()), m) == F(1, a), "one-round quotient guessing gap")
    print(name, "conditional sampler validated on", len(cells) * m * m,
          "old-cell/question pairs, full residual triple assignments", len(outcomes) ** 3)
    return len(cells) * m * m


def raw_observation_examples():
    five = LOOPS["L5"]
    base = [(x, y, five[x][y]) for x, y in product(range(5), repeat=2)]
    atom = (0, 0, 0)
    frozen = [t for t in base if t == atom]
    conditional, uniform = F(frozen.count(atom), len(frozen)), F(base.count(atom), len(base))
    check((conditional, uniform) == (1, F(1, 25)), "conditioning on the target itself")

    def multiply(x, y):
        a, u = divmod(x, 5)
        b, v = divmod(y, 5)
        if a == b == 0:
            return five[u][v]
        if a == b == 1:
            return (1 + v - u) % 5
        return 5 + (u + v) % 5

    q = [[multiply(x, y) for y in range(10)] for x in range(10)]
    letters = list(range(10))
    check(all(sorted(row) == letters for row in list(q) + list(zip(*q))), "order-ten Latin property")
    check(q[0] == letters == [row[0] for row in q], "order-ten identity")
    check(all(q[x][y] // 5 == ((x // 5) ^ (y // 5)) for x, y in product(letters, repeat=2)),
          "order-ten quotient homomorphism")
    odds = range(5, 10)
    check(all(q[x][x] == 1 for x in odds), "odd fiber contains a lift squaring to the identity")
    even_pairs = [(x, y) for x, y in product(letters, repeat=2) if x < 5 and y < 5]
    required_mass = F(even_pairs.count((0, 1)), len(even_pairs))
    check(required_mass == F(1, 25), "two-position required atom")
    # With the live input (0,0,0) giving even outputs (0,1), beta=gamma
    # and gamma(x)=alpha(x)*1. Propagate the five possible images of the odd letter 5.
    right_one = [row[1] for row in q]
    for gamma_odd in odds:
        alpha_odd = right_one.index(gamma_odd)
        gamma_one = q[alpha_odd][gamma_odd]
        alpha_one = right_one.index(gamma_one)
        check(q[5][5] == 1 and q[1][1] == 0 and q[0][1] == 1, "order-ten witness inputs")
        check((gamma_one, alpha_one, q[alpha_one][gamma_one]) == (2, 4, 0),
              "extra raw observation: an odd output escaped the contradiction")
    print("Frozen target and extra raw observation: exact obstructions on orders five and ten.")
    return {"frozen_target_probability": str(conditional), "uniform_target_probability": str(uniform),
            "extra_raw_required_mass": str(required_mass), "odd_images_excluded": len(odds)}


def quotient_phase_and_mixture():
    q = LOOPS["L6/C2"]
    m = len(q)
    phase = lambda w: (-1) ** sum(x // 3 for x in w)
    pw = Power(q, 3, 2)
    signs = [phase(w) for w in pw.words]
    check(pw.corr_sum(signs, signs, signs) == pw.size ** 2, "degree-three perfect correlation")
    for axis_group in pw.fibers:
        check(all(sum(signs[j] for j in fiber) == 0 for fiber in axis_group), "pure top degree")
    for name in ("L5", "L6", "L6/C2"):
        m = len(LOOPS[name])
        atoms = list(product(range(m), repeat=2))
        uniform = F(1, m * m)
        mu = [F(1 + m * (x == y), 2 * m * m) for x, y in atoms]
        lam = min(mu) / uniform
        residual = [(p - lam * uniform) / (1 - lam) for p in mu]
        check(min(residual) == 0 and sum(residual) == 1, "law mixture")
        for j, k in product(range(len(atoms)), repeat=2):
            expanded = (lam ** 2 * uniform ** 2 +
                        lam * (1 - lam) * uniform * (residual[j] + residual[k]) +
                        (1 - lam) ** 2 * residual[j] * residual[k])
            check(expanded == mu[j] * mu[k], "two-copy positive-law transfer")
    print("Top-degree quotient character and positive-law mixtures checked.")


def uniform_boolean_counterexample():
    pairs = [(x, (x + shift) % 4) for x, shift in product(range(4), range(2))]
    support = [(x, y, z) for x, y in pairs for z in (0, 1)]
    xy = {(x, y) for x, y, z in support}
    check(len(xy) == 8 and len(set(x for x, y in xy)) == len(set(y for x, y in xy)) == 4,
          "uniform non-Latin example must miss active pairs")
    for a, b in ((0, 1), (0, 2), (1, 2)):
        edges = {(t[a], t[b]) for t in support}
        left, right = {0}, set()
        while True:
            enlarged_right = right | {y for x, y in edges if x in left}
            enlarged_left = left | {x for x, y in edges if y in enlarged_right}
            if (left, right) == (enlarged_left, enlarged_right):
                break
            left, right = enlarged_left, enlarged_right
        check(left == {x for x, y in edges} and right == {y for x, y in edges}, "pair graph disconnected")
    marks = Counter((int(x < 2), int(y < 2)) for x, y in pairs)
    check(marks == {(0, 0): 3, (0, 1): 1, (1, 0): 1, (1, 1): 3}, "binary noise law")
    five = LOOPS["L5"]
    lifted = [((a, x), (b, y), (five[a][b], z)) for a, b in product(range(5), repeat=2)
              for x, y, z in support]
    check(len(set(lifted)) == 400, "product support size")
    lifted_marks = Counter((int(x[1] < 2), int(y[1] < 2)) for x, y, z in lifted)
    check(all(lifted_marks[pair] == 50 * w for pair, w in marks.items()), "lifted binary noise")
    for j in range(3):
        other_to_latin = defaultdict(set)
        for question in lifted:
            others = tuple(question[k] for k in range(3) if k != j)
            other_to_latin[others].add(question[j][0])
        check(all(len(values) == 1 for values in other_to_latin.values()), "playerwise obstruction")
    # Confirm the Fourier lower bound directly from the joint counts of the two sums.
    counts = {(0, 0): 1}
    for n in range(1, 32):
        following = Counter()
        for (sx, sy), mass in counts.items():
            for (x, y), multiplicity in marks.items():
                following[sx + x, sy + y] += mass * multiplicity
        counts = following
        if n >= 3 and n % 2:
            k = n // 2
            p = F(comb(2 * k, k), 4 ** k)
            win_both = sum(v for (sx, sy), v in counts.items() if min(sx, sy) > k)
            covariance = F(win_both, 8 ** n) - F(1, 4)
            check(covariance >= n * p ** 2 / 8 > F(1, 16), "Boolean majority covariance")
            check(F(1, 4 * k) <= p ** 2 <= F(1, k + 1), "majority pivotal probability")
    print("Uniform embedding-free support, Boolean majority covariance checked at 15 odd lengths.")


def main():
    source = Path(__file__).resolve()
    source_bytes = source.read_bytes()
    syntax = ast.parse(source_bytes.decode("utf-8"))
    assert_count = sum(isinstance(node, ast.Assert) for node in ast.walk(syntax))
    check(assert_count == 0, "optimizer-dependent assertion in verifier")
    tables = algebra_tests()
    isotope_sizes = small_isotopy_classes()
    bounds = {}
    for name, q in LOOPS.items():
        bounds[name], orbit_sizes = gap_certificate(q)
        tables[name].update({"lambda_squared_strict_upper": str(bounds[name]), "orbit_sizes": orbit_sizes})
        print(name, "lambda^2 <", bounds[name], "ordered-pair orbit sizes", orbit_sizes)
    spectral_tests(bounds)
    mixed_blocks = 0
    color_tests = {}
    for name, a in (("L5", 1), ("L6", 1), ("L6/C2", 2)):
        mixed_blocks += block_tests(name, a)
        color_tests[name] = factor_tests(name, a)
    complex_results = complex_character_tests()
    six_bit = six_bit_aggregate_errors()
    for name in ("L5", "L6"):
        restriction_tests(name)
    long_irregular_path()
    reserve_count = reserve_tests()
    sampler_counts = {}
    for name, a in (("L6/C2", 2), ("L6/C3", 3)):
        sampler_counts[name] = sampler_test(name, a)
    raw_examples = raw_observation_examples()
    quotient_phase_and_mixture()
    uniform_boolean_counterexample()
    summary = {
        "scope": "Finite examples and algebraic certificates for the analytic manuscript",
        "status": "passed", "ast_assert_nodes": assert_count,
        "verifier_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "tables": tables, "reduced_isotopy_class_sizes": isotope_sizes,
        "off_diagonal_real_block_tests": mixed_blocks, "cyclic_guessing_games": color_tests,
        "C3_character_tests": complex_results, "six_bit_aggregate_errors": six_bit,
        "L5_non_self_adjoint_witness": nonsymmetric_row_average(),
        "section_target_forbidden_set_tests": reserve_count, "sampler_old_cell_query_pairs": sampler_counts,
        "raw_observation_examples": raw_examples,
    }
    output = source.with_name("verification_summary.json")
    temporary = NamedTemporaryFile("w", dir=output.parent, encoding="utf-8", delete=False)
    try:
        with temporary:
            json.dump(summary, temporary, indent=2, sort_keys=True)
            temporary.write("\n")
        replace(temporary.name, output)
    finally:
        Path(temporary.name).unlink(missing_ok=True)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
