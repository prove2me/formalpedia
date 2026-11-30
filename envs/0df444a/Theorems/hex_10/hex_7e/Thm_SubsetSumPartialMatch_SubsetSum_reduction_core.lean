-- Prove2me | Theorems.hex_10.hex_7e.Thm_SubsetSumPartialMatch_SubsetSum_reduction_core
-- name    : SubsetSumPartialMatch.SubsetSum.reduction_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:54:33.140183+00:00
-- url     : https://prove2.me/theorems/107ebc5d-7c3e-4804-a48e-fcb55ab2fb63
-- title:
--   Theorem 2.2 for rational parameters
-- statement:
--   This is Theorem 2.2 restricted to rational parameters.
--
--   Let $l,r,\xi,\varepsilon$ be rational numbers such that $(l,r)$ is an admissible exponent pair for half-stars partial match, $\xi>0$, $\varepsilon>0$ and
--   $$l+r\le\tfrac12-2\xi .$$
--   Then subset sum has a randomized algorithm in time
--   $$O\bigl(2^{(1/2-\xi/9+\varepsilon)n}\bigr),$$
--   in the sense of the predicate $\mathrm{Solves}$: one finite randomized program that always halts with *no solution* or a valid witness, answers *no solution* on a yes-instance with probability at most $e^{-n/2}$, and runs within the time bound on every random tape for inputs of length $2^{o(n)}$.
--
--   Theorem 2.2 for real parameters follows, since admissibility is closed upward and rational parameters can be chosen with arbitrarily small loss. Rational parameters let the algorithm compute its thresholds (such as $2^{(1-2\xi/3)n/3}$ and the split point $\ell$) exactly.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, Theorem 2.2 and its proof, pp. 10–15.

import Mathlib
import Definitions.hex_10.hex_33.Def_SubsetSumPartialMatch_SubsetSum_Problem
import Definitions.hex_5f.hex_b6.Def_SubsetSumPartialMatch_SubsetSum_PartialMatch

namespace SubsetSumPartialMatch.SubsetSum

/-- Theorem 2.2 for rational parameters. If `(l, r)` is an admissible exponent pair with `l, r`
rational, `ξ > 0` and `ε > 0` are rational, and `l + r ≤ 1/2 - 2ξ`, then subset sum has a
randomized algorithm in time `O(2^{(1/2-ξ/9+ε)n})`. -/
theorem reduction_core (l r ξ ε : ℚ) (hadm : AdmissiblePair (l : ℝ) (r : ℝ)) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    SolvesSubsetSumIn (1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) := by sorry

end SubsetSumPartialMatch.SubsetSum
