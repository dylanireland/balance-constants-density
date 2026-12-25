# Every rational number in [0.41, 1/2] is a balance constant

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.07613](https://hexagonmath.org/2612.07613).

In 1999 Graham Brightwell asked how certain numbers, the balance constants of partial orders, are distributed just
below 1/2 [1]. The paper in this repository, [paper.tex](paper.tex), shows that every fraction between 0.41 and 1/2 is
one of them.

## Balance constants

Take a list of tasks and some rules of the form "a has to be done before b". Mathematicians call such a set of
rules a partial order, and an order of the tasks that obeys all rules a linear extension. Choose one of these
orders at random, all with the same chance. Some pairs of tasks are decided by the rules. For the others one can
ask how often each of the two comes first.

With three tasks x, y, z and the single rule "x before y" there are three allowed orders.

| Allowed order | Which comes first, x or z? | Which comes first, y or z? |
| --- | --- | --- |
| z x y | z | z |
| x z y | x | z |
| x y z | x | y |

In both pairs the rarer case has a share of 1/3. The balance constant of a partial order is the largest share of
this kind that one of its pairs has. It is at most 1/2, and it is 1/2 if some pair is like a fair coin toss. The
partial order above has the balance constant 1/3. The well known 1/3-2/3 conjecture says that no smaller value is
possible unless the rules leave only one order. A proof was announced in December 2026. The results here do not use it.

## The questions and the answers

Which numbers are balance constants? They are always fractions, because one divides a number of orders by another one.
Brightwell asked whether they come as close as one likes to every number of some interval that ends at 1/2, how long this
interval can be, and whether every fraction in some interval is a balance constant. The same questions were asked for
two special kinds of partial orders: those of width two, where among any three tasks there are always two whose order is
fixed by the rules, and the infinite ones in which every task has only a bounded number of undecided partners. The
second kind is called thin.

The paper proves:

- Every fraction from 0.41 to 1/2 is the balance constant of a finite partial order of width two. A fraction with
  denominator q needs at most about (log q)^2 tasks, up to a constant factor.
- The balance constants of finite partial orders of width two come as close as one likes to every number between 2/5
  and 1/2.
- Every number from 0.395 to 1/2, also an irrational one, is the balance constant of an infinite thin partial order.
- For partial orders of width w, for every w from 2 on, all fractions from 0.41 to 1/2 above their smallest possible
  values occur. By a recent theorem of Aires [2] there is nothing else if w is large, except possibly the smallest value.

How far down these statements go is open.

**Density was found earlier.** Xiyu Chen showed in a preprint of 28 November 2026,
[random-linear-extensions](https://github.com/Qalaisa/random-linear-extensions), that these numbers come as close as one
likes to every number between 99/224 = 0.442 and 1/2, already for width two and with at most six undecided partners
for every task. The first version of this paper did not know that. New here are the statement about every fraction, the
range from 2/5 to 99/224, and the statement about infinite thin partial orders.

## An example

The number 4/9 comes from seven tasks x1, ..., x5, y1, y2. The rules are x1 before x2 before x3 before x4 before x5,
y1 before y2, and x2 before y2. There are 18 allowed orders, and y1 comes before x2 in 8 of them. No other pair is
closer to a fair coin toss, so the balance constant is 8/18 = 4/9. The paper shows how to find these rules from the number.

## The idea of the proof

Partial orders of width two can be drawn as strips of grid points, and their allowed orders are the paths through the
strip. The share of a pair in the middle of the strip depends on two ratios, one for each side. Each ratio is a fraction,
and a fraction can be taken apart step by step as in the Euclidean algorithm. Every step adds a small piece to the strip.
One has to choose the pieces in such a way that all other pairs are less balanced, and that the numerators and
denominators become smaller in the long run until the strip can be closed.

That a suitable piece always exists is a finite statement about 152 pieces and about two million intervals. It was
found and checked by computer. For the interval from 0.49 to 1/2 the paper also proves the second and the third
statement without a computer. That proof uses continued fractions and a lemma of Newhouse about sets with gaps.

## Check it

    python3 verify.py
    python3 second_check.py

This needs Python 3.8 or later and no other packages. Each program takes less than a minute, and the last line has to be
CONFIRMED. The two programs share no code and use only whole numbers and fractions for the proof. In this short form they
check the finite statement for 5/12 in place of 0.41, which needs only 60 pieces. The full statement takes about two
minutes:

    python3 verify.py full
    python3 second_check.py full

The first program also builds partial orders for given fractions, and with "full" it finds for example one with 120
tasks for 271828182845904/600000000000001. The second program tests those in examples.json. Both compute the balance
constants from the rules alone.

| File | Contents |
| --- | --- |
| cover_41_100.txt.gz, cover_5_12.txt.gz | the pieces and intervals for the fractions from 0.41 and from 5/12 |
| cover_79_200.txt.gz, ends_79_200.txt | the same for the statements about all numbers, and the pieces that close a strip |
| words_41_100.txt, words_5_12.txt, words_79_200.txt | the pieces alone, as input for cover.c |
| cover.c | the program that found the intervals; the proof does not depend on it |
| examples.json | fourteen fractions with their partial orders |

A piece is written as a word in the letters U, L, E, F. The letters say how the two ends of the next row of the strip move:
not at all, both by one, only the second one, only the first one. In examples.json the word "left" is turned around and put
before the word "right", as in Lemma 3.1 of the paper.

## Earlier work

- The 1/3-2/3 conjecture and most of the questions are described in Brightwell's survey [1].
- Kravitz and Sah [3] used the narrowest strips and connected their numbers of linear extensions with the Stern-Brocot
  tree. Chan and Pak [4] continued this with generalized continued fractions.
- Sah [5] proved that there is a gap above 1/3 for width two, and asked in general what the sets of balance
  constants look like.
- Aires [2] proved that the balance constant tends to 1/2 if the width grows, a conjecture of Kahn and Saks.
- The lemma of Newhouse is used in the form given by Falconer and Yavicoli [6].

How the work was made is stated in the Acknowledgments of the paper.

1. G. Brightwell, [Balanced pairs in partial orders](https://doi.org/10.1016/S0012-365X(98)00311-2), *Discrete
   Mathematics* 201 (1999), 25-52.
2. M. Aires, [Proof of the Kahn-Saks conjecture](https://arxiv.org/abs/2609.30895), preprint, 2026.
3. N. Kravitz and A. Sah, [Linear extension numbers of n-element posets](https://arxiv.org/abs/1906.06036), *Order* 38
   (2021), 49-66.
4. S. H. Chan and I. Pak, [Linear extensions and continued fractions](https://arxiv.org/abs/2401.09723), *European
   Journal of Combinatorics* 122 (2024), 104018.
5. A. Sah, [Improving the 1/3-2/3 conjecture for width two posets](https://arxiv.org/abs/1811.01500), *Combinatorica* 41
   (2021), 99-126.
6. K. Falconer and A. Yavicoli, [Intersections of thick compact sets in R^d](https://arxiv.org/abs/2102.01186),
   *Mathematische Zeitschrift* 301 (2022), 2291-2315.

The paper has the full list of references.

## License and citation

Programs and data: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
