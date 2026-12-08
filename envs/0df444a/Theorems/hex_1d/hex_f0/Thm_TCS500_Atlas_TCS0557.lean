-- Prove2me | Theorems.hex_1d.hex_f0.Thm_TCS500_Atlas_TCS0557
-- name    : TCS500.Atlas.TCS0557
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:22.894555+00:00
-- url     : https://prove2.me/theorems/1df026b3-505e-5baa-8b97-504c70080929
-- title:
--   Truly subquadratic algorithms for 3SUM (TCS-0557)
-- statement:
--   Is there a constant $\varepsilon\in(0,1)$ such that, for every fixed integer $B\ge1$, a uniform randomized Las Vegas algorithm solves integer 3SUM with worst-case expected time $O(n^{2-\varepsilon})$ on the word RAM defined below? An input consists of three lists $A,B',C$, each containing at most $n$ integers in $[-n^B,n^B]$, and the task is to decide whether
--
--
--   $$
--   \exists a\in A\ \exists b\in B'\ \exists c\in C:\quad a+b=c.
--   $$
--
--
--   The algorithm and hidden constant may depend on the fixed universe exponent $B$; the saving $\varepsilon$ must be independent of $B$. This selects the polynomial-universe integer version of the source's question, with the expected-time convention used by Kopelowitz–Pettie–Porat.
--
--   The size parameter $n\ge2$ bounds the length of each of the three lists. Repeated values are allowed and do not affect the answer; each chosen value comes from its prescribed list. A triple may contain equal numerical values from different lists. There is no single-list distinctness condition. Integers are supplied explicitly in signed binary and fit in one word of
--
--
--   $$
--   w=\left\lceil(B+3)\log_2(n+1)\right\rceil
--   $$
--
--
--   bits. The target equation is equality of ordinary integers, not congruence modulo the word size.
--
--   For each fixed $B$, a uniform word-RAM algorithm has a finite program independent of $n$ and of all list contents. Its memory cells contain $w$-bit words and are addressed by words. Initially only the input and its lengths are present; other cells are zero. Unit-cost instructions are reading or writing a word, copying, comparing, branching, addition, subtraction and multiplication modulo $2^w$, integer quotient and remainder for a nonzero divisor, bitwise Boolean operations, and shifts by a word-specified amount; a shift by at least $w$ yields zero. Division by zero can be defined to return zero. The program may obtain an independent uniformly random $w$-bit word at unit cost. There is no arbitrary-precision unit-cost arithmetic, real-number operation, oracle or nonuniform lookup table. Any table construction, sorting and preprocessing count toward the runtime. Arithmetic on more than one word must be implemented by these instructions.
--
--   Las Vegas means that the program halts with probability one and every output produced is correct; randomization affects its runtime, not its answer. The required bound means that for each $B$ there are $K_B,n_B$ such that the expected number of instructions is at most $K_B n^{2-\varepsilon}$ on every valid instance with $n\ge n_B$. Expectation is over the program's random words, followed by a worst case over the input lists. All smaller valid instances must also be decided correctly with finite expected time. No average-case input distribution or reusable preprocessing is supplied.
--
--   Give a complete mathematically correct Lean-checked proof of the existence claim, including one positive exponent saving uniform over every fixed $B$, correctness, almost-sure termination and the expected instruction bound; or prove its negation. Negation means that for every $\varepsilon>0$ some fixed polynomial universe admits no algorithm meeting that saving. An improvement by logarithmic factors alone, a fast data-structure query after expensive preprocessing, a restricted comparison-tree lower bound, or a Monte Carlo algorithm without the stipulated zero-error guarantee does not settle this selected target.
-- source:
--   TCS-0557, Truly subquadratic algorithms for 3SUM, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0557. Erik D. Demaine; Joseph S. B. Mitchell; Joseph O’Rourke (editors) The Open Problems Project: 3SUM Hard Problems, Problem 11: the three-set integer formulation and the modern n^{2−epsilon} question, distinguishing it from known logarithmic-factor improvements. https://topp.openproblem.net/p11. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/ThreeSum/Card.lean (TCS500.ThreeSum.RAM.Statement).

import Definitions.hex_15.hex_0f.Def_TCS500_Atlas_ThreeSumWordRAM
open TCS500.ThreeSum TCS500.ThreeSum.RAM

theorem TCS500.Atlas.TCS0557 :
    ∃ d : Nat, 2 ≤ d ∧ ∀ B : Nat, 1 ≤ B →
    ∃ (P : Program) (T : Nat → Nat) (K n₀ : Nat), 0 < K ∧
      (∀ n, n₀ ≤ n → T n ^ d ≤ K * n ^ (2*d - 1)) ∧
      ∀ (n : Nat) (x : Instance), 2 ≤ n → x.lengthBound n → x.magnitudeBound (n^B) →
        let s := initial (width n B) x
        (∀ t, correctThrough x.yes P t s) ∧ (∀ t, cappedMean P t s ≤ (T n : Rat)) := by sorry
