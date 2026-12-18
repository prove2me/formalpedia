-- Prove2me | solution 1 for PriorAgnosticAgg.regret_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:44:26.890868+00:00
-- url     : https://prove2.me/submissions/db1d9b79-799e-4312-9251-d1f9c418120d

import Mathlib
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1

universe u

namespace PriorAgnosticAgg

open MeasureTheory

/-- The expansion step in the proof of Lemma 2.1 (arXiv:2604.24517v2, Appendix A, p. 27), with the
outcome `ω ∼ Bern(t)` integrated out: for all reals `y, b, t`,
`E[(y − ω)²] − E[(b − ω)²] = (y − b)² + 2 (y − b)(b − t)`. -/
theorem outcomeLoss_sub_expand (y b t : ℝ) :
    outcomeLoss y t - outcomeLoss b t = (y - b) ^ 2 + 2 * (y - b) * (b - t) := by
  unfold outcomeLoss; ring

/-- Optimality of the omniscient benchmark (arXiv:2604.24517v2, p. 6): for every state space, every
information structure and every (Borel measurable) aggregation function `f`, the regret
`L(f | Θ, π)` is nonnegative. -/
theorem regret_nonneg (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) : 0 ≤ regret f I := by
  rw [lemma_2_1 f hf hfm I]
  exact integral_nonneg fun p => sq_nonneg _

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) : 0 ≤ regret f I :=
  regret_nonneg f hf hfm I
