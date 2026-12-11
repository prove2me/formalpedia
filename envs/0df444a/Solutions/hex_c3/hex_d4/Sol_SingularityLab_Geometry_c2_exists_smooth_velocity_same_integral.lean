-- Prove2me | solution 1 for SingularityLab.Geometry.c2_exists_smooth_velocity_same_integral
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:21:28.264089+00:00
-- url     : https://prove2.me/submissions/1d266ad6-512e-4ac6-b2d6-00906b9cac53

import Mathlib
import Definitions.hex_30.hex_b4.Def_SingularityLab_C2ProofContext_Geometry_C2SmoothVelocityIntegral


section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- GENUINE C-infinity approximation with preserved mean displacement. The
constant correction is small by an actual integral norm estimate, rather than
assuming the target endpoint is attained. -/
private theorem __p2m_sourceProof_af536136804157e0 {v : ℝ → E}
    (hv : Continuous v) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ w : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∫ t in a..b, w t) = ∫ t in a..b, v t ∧
      ∀ t : ℝ, ‖w t - v t‖ < ε := by
  let η : ℝ := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨w₀, hw₀, happ, hsupp⟩ := hv.exists_contDiff_approx (⊤ : ℕ∞)
    (continuous_const : Continuous fun _ : ℝ => η) (fun _ => hη)
  let q : E := (b - a)⁻¹ • ∫ t in a..b, (v t - w₀ t)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnormI : ‖∫ t in a..b, (v t - w₀ t)‖ ≤ η * (b - a) := by
    have hbound : ∀ t ∈ Set.uIoc a b, ‖v t - w₀ t‖ ≤ η := by
      intro t ht
      simpa only [dist_eq_norm, norm_sub_rev] using (happ t).le
    simpa only [abs_of_pos hba] using norm_integral_le_of_norm_le_const hbound
  have hq : ‖q‖ ≤ η := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hba)]
    calc
      (b - a)⁻¹ * ‖∫ t in a..b, (v t - w₀ t)‖ ≤
          (b - a)⁻¹ * (η * (b - a)) :=
        mul_le_mul_of_nonneg_left hnormI (inv_pos.mpr hba).le
      _ = η := by field_simp
  refine ⟨fun t => w₀ t + q, hw₀.add contDiff_const, ?_, fun t => ?_⟩
  · rw [integral_add (hw₀.continuous.intervalIntegrable a b)
      (intervalIntegrable_const), intervalIntegral.integral_const]
    have hqI : (b - a) • q = ∫ t in a..b, (v t - w₀ t) := by
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hba.ne', one_smul]
    rw [hqI, integral_sub (hv.intervalIntegrable a b) (hw₀.continuous.intervalIntegrable a b)]
    abel
  · have happrox : ‖w₀ t - v t‖ < η := by simpa only [dist_eq_norm] using happ t
    calc
      ‖(w₀ t + q) - v t‖ = ‖(w₀ t - v t) + q‖ := by congr 1; abel
      _ ≤ ‖w₀ t - v t‖ + ‖q‖ := norm_add_le _ _
      _ < η + η := add_lt_add_of_lt_of_le happrox hq
      _ < ε := by dsimp only [η]; linarith











end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_af536136804157e0) := @SingularityLab.Geometry.__p2m_sourceProof_af536136804157e0
