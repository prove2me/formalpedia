-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_height_subst_010ee3253d26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:45:40.71304+00:00
-- url     : https://prove2.me/submissions/63c12317-f08a-42ba-9d10-5d72cebdd84a

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereLongitudeCoordinates
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ z, (if ρ ^ 2 + z ^ 2 < 1 then g (z / Real.sqrt (ρ ^ 2 + z ^ 2)) else 0) =
      ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (ρ / Real.sqrt (1 - c ^ 2) ^ 3) *
        (if ρ ^ 2 < 1 - c ^ 2 then g c else 0) := by
  set f : ℝ → ℝ := fun c => ρ * c / Real.sqrt (1 - c ^ 2) with hf
  have hpos : ∀ c ∈ Ioo (-1 : ℝ) 1, 0 < 1 - c ^ 2 := fun c hc => by
    have : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
    linarith
  have key : ∀ c ∈ Ioo (-1 : ℝ) 1,
      Real.sqrt (ρ ^ 2 + f c ^ 2) = ρ / Real.sqrt (1 - c ^ 2) ∧
      f c / Real.sqrt (ρ ^ 2 + f c ^ 2) = c := by
    intro c hc
    have hw : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 (hpos c hc)
    have hw2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (hpos c hc).le
    have e1 : ρ ^ 2 + f c ^ 2 = (ρ / Real.sqrt (1 - c ^ 2)) ^ 2 := by
      simp only [hf]
      field_simp
      linear_combination hw2
    have e2 : Real.sqrt (ρ ^ 2 + f c ^ 2) = ρ / Real.sqrt (1 - c ^ 2) := by
      rw [e1]; exact Real.sqrt_sq (div_pos hρ hw).le
    refine ⟨e2, ?_⟩
    rw [e2]; simp only [hf]; field_simp
  have himg : f '' Ioo (-1 : ℝ) 1 = univ := by
    refine eq_univ_of_forall fun z => ?_
    set r := Real.sqrt (ρ ^ 2 + z ^ 2)
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r ^ 2 = ρ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have hc2 : (z / r) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]; nlinarith
    have hc : z / r ∈ Ioo (-1 : ℝ) 1 := by
      have := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hc2)
      exact ⟨this.1, this.2⟩
    refine ⟨z / r, hc, ?_⟩
    have hs : Real.sqrt (1 - (z / r) ^ 2) = ρ / r := by
      rw [show 1 - (z / r) ^ 2 = (ρ / r) ^ 2 by field_simp; linarith]
      exact Real.sqrt_sq (div_pos hρ hr0).le
    simp only [hf, hs]
    field_simp
  have hinj : InjOn f (Ioo (-1 : ℝ) 1) := fun a ha b hb hab => by
    rw [← (key a ha).2, ← (key b hb).2, hab]
  have hderiv : ∀ c ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt f (ρ / Real.sqrt (1 - c ^ 2) ^ 3) (Ioo (-1 : ℝ) 1) c := by
    intro c hc
    have hw : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 (hpos c hc)
    have hw2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (hpos c hc).le
    have h1 : HasDerivAt (fun c : ℝ => 1 - c ^ 2) (-(2 * c)) c := by
      simpa using (hasDerivAt_pow 2 c).const_sub 1
    have h2 := h1.sqrt (hpos c hc).ne'
    have h3 := ((hasDerivAt_id c).const_mul ρ).div h2 hw.ne'
    have h4 : HasDerivAt f ((ρ * 1 * Real.sqrt (1 - c ^ 2) - ρ * id c * (-(2 * c) /
        (2 * Real.sqrt (1 - c ^ 2)))) / Real.sqrt (1 - c ^ 2) ^ 2) c := h3
    refine (h4.congr_deriv ?_).hasDerivWithinAt
    simp only [id, mul_one]
    field_simp
    linear_combination hw2
  rw [← setLIntegral_univ, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
  have hw : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 (hpos c hc)
  have hw2 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (hpos c hc).le
  rw [abs_of_pos (by positivity), (key c hc).2]
  congr 1
  have e : ρ ^ 2 + f c ^ 2 < 1 ↔ ρ ^ 2 < 1 - c ^ 2 := by
    have h1c := (hpos c hc).ne'
    have e1 : ρ ^ 2 + f c ^ 2 = ρ ^ 2 / (1 - c ^ 2) := by
      simp only [hf]; rw [div_pow, hw2]; field_simp; ring
    rw [e1, div_lt_one (hpos c hc)]
  simp only [e]
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
