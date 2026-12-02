-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_unifiedFrameError_commutator_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:12.54401+00:00
-- url     : https://prove2.me/submissions/98808a67-5e18-48a6-8591-2f62e13f1651

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_90.hex_17.Thm_UnitaryProducts_PaperProof_frameBound_positive_tail
public import Theorems.hex_8e.hex_b7.Thm_UnitaryProducts_PaperProof_unifiedFrameError_commutator_closed
public import Theorems.hex_84.hex_fa.Thm_UnitaryProducts_PaperProof_norm_frameOp_sub_zero_le
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f4.hex_1a.Thm_UnitaryProducts_norm_adL_apply_le
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (B D : 𝕄) :
    ‖unifiedFrameError Ω (adL Ω B) D‖ ≤
      4 * (frameBound w - frameBound 0) * ‖B‖ * ‖D‖ := by
  have ha : ‖I • adL Ω‖ < 2 * π := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (show ‖adL Ω‖ ≤ w by
      simpa only [pow_one] using ad_power_norm_le hΩ hwidth 1).trans_lt hw
  have htail : 0 ≤ frameBound w - frameBound 0 := by
    rw [← frameBound_positive_tail hw0 hw]
    exact tsum_nonneg (fun n ↦ mul_nonneg (frameCoeff_nonneg _) (pow_nonneg hw0 _))
  have hc (E : 𝕄) : ‖adL B E‖ ≤ 2 * ‖B‖ * ‖E‖ := by
    simpa only [zero_smul, sub_zero] using norm_adL_apply_le B E 0
  rw [unifiedFrameError_commutator_closed Ω B D ha]
  calc
    _ ≤ ‖frameOp Ω (adL B D) - (frameBound 0 : ℂ) • adL B D‖ +
        ‖adL B (frameOp Ω D - (frameBound 0 : ℂ) • D)‖ := norm_sub_le _ _
    _ ≤ (frameBound w - frameBound 0) * ‖adL B D‖ +
        2 * ‖B‖ * ‖frameOp Ω D - (frameBound 0 : ℂ) • D‖ :=
      add_le_add (norm_frameOp_sub_zero_le hΩ hw0 hw hwidth _) (hc _)
    _ ≤ (frameBound w - frameBound 0) * (2 * ‖B‖ * ‖D‖) +
        2 * ‖B‖ * ((frameBound w - frameBound 0) * ‖D‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hc D) htail)
        (mul_le_mul_of_nonneg_left (norm_frameOp_sub_zero_le hΩ hw0 hw hwidth D)
          (by positivity))
    _ = _ := by ring
end UnitaryProducts.PaperProof
