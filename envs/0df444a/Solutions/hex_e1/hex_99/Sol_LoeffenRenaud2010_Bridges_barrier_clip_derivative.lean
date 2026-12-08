-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_clip_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:27:50.285582+00:00
-- url     : https://prove2.me/submissions/1495af87-8429-43ae-8f1c-47197365ce49

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (b : ℝ) (hg : HasDerivAt g 1 b)
    (hgd : ∀ t > 0, t < b → DifferentiableAt ℝ g t) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    (∀ t > 0, t < b → HasDerivAt v (deriv g t) t) ∧ (∀ t ≥ b, HasDerivAt v 1 t) := by
  let v := fun t => if t ≤ b then g t else t-b+g b
  let l := fun t => t-b+g b
  have hl (t : ℝ) : HasDerivAt l 1 t := ((hasDerivAt_id t).sub_const b).add_const (g b)
  refine ⟨?_,?_⟩
  · intro t ht0 ht
    apply (hgd t ht0 ht).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with z hz
    exact if_pos (mem_Iio.mp hz).le
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl|ht
    · have hL : HasDerivWithinAt v 1 (Iio b) b := by
        apply hg.hasDerivWithinAt.congr
        · intro z hz
          exact if_pos (mem_Iio.mp hz).le
        · exact if_pos le_rfl
      have hR : HasDerivWithinAt v 1 (Ioi b) b := by
        apply (hl b).hasDerivWithinAt.congr
        · intro z hz
          exact if_neg (not_le_of_gt (mem_Ioi.mp hz))
        · simp [l,v]
      exact hasDerivAt_iff_tendsto_slope_left_right.mpr
        ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hL,
          (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hR⟩
    · apply (hl t).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with z hz
      exact if_neg (not_le_of_gt (mem_Ioi.mp hz))
