-- Prove2me | Theorems.hex_05.hex_4e.Thm_FixedEntropy20261210_randomized_exponential_lower
-- name    : FixedEntropy20261210.randomized_exponential_lower
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T20:42:55.06739+00:00
-- url     : https://prove2.me/theorems/054eea03-1f09-5134-9c0e-d24115de225e
-- title:
--   Fixed-negative-entropy lower bound in randomized exponential dimension
-- statement:
--   Let $T\ge1$, $L>0$ and $d\ge32^{2(T+1)}$. For every randomized rule that uses at most $T$ exact first-order queries on each run, some fixed valid objective gives expected error at least $3L\log d/[512(T+1)]$. The expectation is over the algorithm's seed. Entropy mirror descent gives a matching upper bound in order.
--
--   ## Proof by pre-sampled nested coordinate sets
--
--   Use the same log-interpolation objective and nested shells as in the deterministic exponential-dimensional result. Take $n=2(T+1)$, $R=\lfloor d^{1/n}\rfloor\ge32$, $B=\max\{2,R/64\}$ and $c=\sqrt B$. Before seeing any queries or algorithm seed, sample each $A_i$ uniformly from the prescribed-size subsets of $A_{i-1}$, and form the full objective from all $n$ shell vectors.
--
--   At a query $x$, reveal sets until $x(A_i)\le\kappa x(A_{i-1})$, where $\kappa=(B-c)/(B^2-c)$. At that step, the shell comparison of the deterministic proof gives a nonpositive first-order change for every later vector. The negative part is at least $(B-c)x(S_i)/B$ in magnitude, and the positive part is at most $(B-1)x(A_i)$. The prefix oracle therefore returns the full oracle's value and tangent gradient. This stopping condition uses only the newly revealed set, so unrevealed sets retain their original conditional law. If the failure count reaches $n/2$, reveal the remaining sets as a fallback.
--
--   Fixing the seed, a reveal fails with conditional probability at most $1/(R\kappa)=(B+\sqrt B+1)/R\le9/64$, by the conditional mean of $x(A_i)$ and Markov's inequality. A union bound over $n/2$ failed positions among at most $n$ reveals bounds fallback probability by $\binom{n}{n/2}(9/64)^{n/2}<1/5$ for $n\ge4$. Without fallback, at most $T+n/2-1=n-2$ sets have been exposed. The last singleton is uniform within the remaining set, which has at least $R^2$ elements, so the conditional probability that the output places more than half its mass on it is at most $2/R^2$.
--
--   Thus with probability at least $3/4$ over the pre-sampled objective, the error for each fixed seed is at least $L\log c/2\ge L\log d/[128(T+1)]$. The distribution uses finitely many possible objectives. Averaging over the independent seed and then taking one objective from the support gives a fixed input with the same seed-probability guarantee. Nonnegativity of the error yields the expected lower bound $3L\log d/[512(T+1)]$. As in the deterministic proof, group summation handles arbitrary $d\ge R^n$ without changing the allowable oracle model, and entropy mirror descent supplies the upper bound in this dimension regime.
-- source:
--   Sharp first-order query bounds for fixed negative-entropy relative smoothness, v2 (10 December 2026). Introduction, randomized exponential-dimension regime. Author proof note on entropy relative smoothness dated 8 December 2026, Theorem 1 and Sections 2–3.

import Definitions.hex_e0.hex_c3.Def_FixedEntropy20261210_Randomized

open FixedEntropy20261210

theorem FixedEntropy20261210.randomized_exponential_lower
    (d T : ℕ) (L : ℝ) (hT : 1 ≤ T) (hL : 0 < L) (hd : 32^(2*(T+1)) ≤ d) :
    RandomUnavoidable d T L (3 * L * Real.log (d : ℝ) / (512*((T : ℝ)+1))) := by sorry
