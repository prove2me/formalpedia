-- Prove2me | solution 1 for GlobalTheory.FibreInt.fibreIntegral_flatForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:40:51.587711+00:00
-- url     : https://prove2.me/submissions/cfbe07a3-1c2d-48cd-b72b-b8e9cf65361e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne
import Theorems.hex_f6.hex_d3.Thm_GlobalTheory_FibreInt_riem_flatOf_single
import Theorems.hex_e9.hex_6b.Thm_GlobalTheory_FibreInt_flatForm_apply
import Theorems.hex_cd.hex_03.Thm_GlobalTheory_T_period_map_flat_derivative
import Theorems.hex_2e.hex_62.Thm_GlobalTheory_T_volume_period_torus_eq_det_imaginary
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_T_wedge_power_eq_factorial_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreInt
namespace GlobalTheory.FibreInt
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → ∀ b ∈ B, fibreInt τ (om0 τ) b = 1 := by
  intro g E _ _ _ B τ hτ b hb
  obtain ⟨hsym, hpos⟩ := hτ.2.2 b hb
  have hc : ∀ z : Fin g → ℂ, wedgePow (om0 τ (b, z)) g (fun k => ((0 : E),
      Pi.single k.1 (if k.2 = 0 then (1 : ℂ) else Complex.I))) / (g.factorial : ℝ)
        = ((τ b).map Complex.im)⁻¹.det := by
    intro z
    rw [GlobalTheory.T.wedge_power_eq_factorial_det (om0 τ (b, z)) g _ ((τ b).map Complex.im)⁻¹ᵀ]
    · rw [det_transpose]
      field_simp
    all_goals intro i j; simp only [flatForm_apply, GlobalTheory.T.period_map_flat_derivative hτ b hb]
    · simpa using (riem_flatOf_single (τ b) hsym i j).1
    · simpa using (riem_flatOf_single (τ b) hsym i j).2.1
    · simpa using (riem_flatOf_single (τ b) hsym i j).2.2
  unfold fibreInt
  simp only [hc]
  rw [setIntegral_const, measureReal_def, GlobalTheory.T.volume_period_torus_eq_det_imaginary, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos hpos.det_pos, smul_eq_mul, det_nonsing_inv, Ring.inverse_eq_inv',
    mul_inv_cancel₀ hpos.det_pos.ne']
end GlobalTheory.FibreInt
