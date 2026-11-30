-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:05:52.233659+00:00
-- url     : https://prove2.me/submissions/ee24df79-bcc2-4c4f-91d9-cca3b4d39af3

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Theorems.hex_d4.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_one_add_pow_three_le_57bd381f7434

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
theorem _root_.solution (c : ℝ) :
    ∫⁻ y : Fin 1 → ℂ, ENNReal.ofReal (c * ((1 + ‖y 0‖ ^ 2) ^ 2)⁻¹) < ⊤ := by
  have hfin : (Module.finrank ℝ (Fin 1 → ℂ) : ℝ) < 3 := by
    rw [Module.finrank_pi_fintype]; simp; norm_num
  have hI := finite_integral_one_add_norm (E := Fin 1 → ℂ) (μ := volume) hfin
  have hpt : ∀ y : Fin 1 → ℂ, ENNReal.ofReal (c * ((1 + ‖y 0‖ ^ 2) ^ 2)⁻¹) ≤
      ENNReal.ofReal (4 * |c|) * ENNReal.ofReal ((1 + ‖y‖) ^ (-(3 : ℝ))) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hy : ‖y‖ ≤ ‖y 0‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      rw [Subsingleton.elim i 0]
    have hr : (1 + ‖y‖) ^ (-(3 : ℝ)) = ((1 + ‖y‖) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [hr]
    have he : ((1 + ‖y 0‖ ^ 2) ^ 2)⁻¹ ≤ 4 * ((1 + ‖y 0‖) ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [one_add_pow_three_le ‖y 0‖ (norm_nonneg _)]
    have hmono : ((1 + ‖y 0‖) ^ 3)⁻¹ ≤ ((1 + ‖y‖) ^ 3)⁻¹ := by
      apply inv_anti₀ (by positivity)
      gcongr
    calc c * ((1 + ‖y 0‖ ^ 2) ^ 2)⁻¹ ≤ |c| * ((1 + ‖y 0‖ ^ 2) ^ 2)⁻¹ := by
          gcongr; exact le_abs_self c
      _ ≤ |c| * (4 * ((1 + ‖y 0‖) ^ 3)⁻¹) := by gcongr
      _ ≤ |c| * (4 * ((1 + ‖y‖) ^ 3)⁻¹) := by gcongr
      _ = 4 * |c| * ((1 + ‖y‖) ^ 3)⁻¹ := by ring
  calc ∫⁻ y : Fin 1 → ℂ, ENNReal.ofReal (c * ((1 + ‖y 0‖ ^ 2) ^ 2)⁻¹)
      ≤ ∫⁻ y : Fin 1 → ℂ, ENNReal.ofReal (4 * |c|) * ENNReal.ofReal ((1 + ‖y‖) ^ (-(3 : ℝ))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (4 * |c|) * ∫⁻ y : Fin 1 → ℂ, ENNReal.ofReal ((1 + ‖y‖) ^ (-(3 : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
