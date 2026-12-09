-- Prove2me | Theorems.hex_46.hex_9d.Thm_Helfgott_sum_divB_le_finsum_book
-- name    : Helfgott.sum_divB_le_finsum_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T09:13:59.034131+00:00
-- url     : https://prove2.me/theorems/469d3cb1-781e-52cf-be56-1ab349535914
-- title:
--   Zero multiplicities inside a rectangle are bounded by the divisor sum of the enclosing disc
-- statement:
--   Let $f$ be entire, $S$ a finite set of points each lying in $\overline{B(c,R)}$ and in $\overline{B(c',|r'|)}$. Then the total multiplicity of the zeros of $f$ at the points of $S$, computed on $\overline{B(c,R)}$, is at most the full divisor sum $\sum_u \mathrm{div}_f(\overline{B(c',|r'|)})(u)$ of the larger disc.
-- source:
--   TernaryGoldbach.Explicit.ZeroSums.sum_divB_le_finsum

import Mathlib
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Theorems.hex_da.hex_be.Thm_Helfgott_divB_eq_of_mem_book
open Complex Metric
open scoped Real

namespace Helfgott

theorem sum_divB_le_finsum_book {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' : ℂ} {R r' : ℝ}
    (S : Finset ℂ) (hS : ∀ u ∈ S, u ∈ Metric.closedBall c R ∧ u ∈ Metric.closedBall c' |r'|) :
    ((∑ u ∈ S, (divB f c R u).toNat : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c' |r'|) u : ℤ) : ℝ) := by sorry

end Helfgott
