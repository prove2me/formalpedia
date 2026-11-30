-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.exists_far_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:11:44.053843+00:00
-- url     : https://prove2.me/submissions/b68bd2b7-9454-43fd-9a1c-95ee9d1ed8cb

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (z : Fin D → ℂ) {s : ℝ} (hs : 0 < s) :
    ∃ x ∈ closedBall z s, (∀ i, s ≤ ‖x i‖) ∧ ‖x‖ ≤ ‖z‖ + s := by
  classical
  let u : Fin D → ℂ := fun i => if z i = 0 then 1 else z i / (‖z i‖ : ℂ)
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    by_cases h : z i = 0
    · simp [u, h]
    · simp only [u, if_neg h, norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr h)
  let w : Fin D → ℂ := fun i => (s : ℂ) * u i
  have hw : ‖w‖ ≤ s := by
    refine (pi_norm_le_iff_of_nonneg hs.le).mpr fun i => ?_
    simp [w, norm_mul, hu, abs_of_pos hs]
  refine ⟨z + w, ?_, fun i => ?_, (norm_add_le _ _).trans (by linarith)⟩
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hw
  · by_cases h : z i = 0
    · simp [w, u, h, abs_of_pos hs]
    · have hzi : 0 < ‖z i‖ := norm_pos_iff.mpr h
      have hc : (‖z i‖ : ℂ) ≠ 0 := by exact_mod_cast hzi.ne'
      have e : (z + w) i = ((‖z i‖ + s) / ‖z i‖ : ℝ) * z i := by
        simp only [Pi.add_apply, w, u, if_neg h]
        push_cast
        field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hzi.ne']
      linarith
end ReciprocityTheory.AnForm.P.RegularChartScaling
