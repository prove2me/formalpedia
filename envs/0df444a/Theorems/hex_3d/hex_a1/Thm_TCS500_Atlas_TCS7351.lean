-- Prove2me | Theorems.hex_3d.hex_a1.Thm_TCS500_Atlas_TCS7351
-- name    : TCS500.Atlas.TCS7351
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:39.526359+00:00
-- url     : https://prove2.me/theorems/3da1bc9d-c825-5121-9bcc-f39804d3aadf
-- title:
--   Linear-time exact inversion counting (TCS-7351)
-- statement:
--   Do there exist one uniform deterministic word-RAM algorithm $A$ and a constant $C>0$ such that, for every $n\ge2$ and every explicitly listed permutation $\pi$ of $[n]=\{1,\ldots,n\}$, $A$ outputs
--
--   $$
--   \operatorname{Inv}(\pi)=|\{(i,j)\in[n]^2:i<j\ \text{and}\ \pi(i)>\pi(j)\}|
--   $$
--
--    exactly, using at most $Cn$ machine instructions in the worst case? The word length and allowed instructions are specified below. The constant and the program must be independent of $n$ and $\pi$.
--
--   The input contains $n$ and the array $\pi(1),\ldots,\pi(n)$, promised to contain each integer from one through $n$ exactly once. The output is the single integer inversion count, between zero and $n(n-1)/2$. Use a uniform word RAM with word length $w=d\lceil\log_{2}(n+2)\rceil$, for a fixed positive integer $d$ chosen with the algorithm and large enough for its addresses and input values. Unit-cost instructions are word reads/writes, copying, comparisons, branching, Boolean operations, shifts, addition, subtraction and multiplication modulo $2^{w}$, and integer quotient and remainder with nonzero divisor. Shifts by at least $w$ return zero. Multiword computation is charged by its component instructions. The fixed finite program receives no advice or precomputed tables; all initialization, preprocessing and output writes count. Choose $d\ge3$, so the count fits in a word. All constants are independent of the permutation and $n$. No randomness is allowed. The values are already ranks, so no conversion from arbitrary ordered keys is required. The array has one entry per word; no compressed representation, streaming restriction or comparison-only restriction is imposed. The algorithm may use auxiliary random-access memory, but allocating, initializing and accessing that memory consumes the counted steps. The output is one word containing the exact nonnegative integer. Neither a list of all inverted pairs nor individual per-position counts are required.
--
--   Give a complete mathematically correct proof checked in Lean of the existence assertion or its negation. A positive answer must specify one fixed program and prove its exact count and linear worst-case running time for every legal permutation in the specified model. A negative answer must exclude all such programs and all fixed constants. A relative-error estimate, an algorithm that is linear only on nearly sorted inputs, an expected-time randomized algorithm, or an improvement still superlinear in the worst case does not meet this target. A conditional lower bound establishes only its stated conditional implication.
-- source:
--   TCS-7351, Linear-time exact inversion counting, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7351. Timothy M. Chan; Mihai Pătraşcu Counting Inversions, Offline Orthogonal Range Counting, and Related Problems, SODA 2010; author manuscript dated 7 July 2009; Sections 1.1–1.2, Corollary 2.2 and Section 4 https://tmc.web.engr.illinois.edu/inv_7_7_09.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean (AtlasA.RAM.TCS7351).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS7351 :
    AtlasA.RAM.TCS7351 := by sorry
