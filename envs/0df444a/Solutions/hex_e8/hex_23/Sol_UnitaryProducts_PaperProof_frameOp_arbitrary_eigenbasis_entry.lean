-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameOp_arbitrary_eigenbasis_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:25.268825+00:00
-- url     : https://prove2.me/submissions/037bec4c-427d-4b61-9738-878e08cdc2db

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
public import Theorems.hex_70.hex_5a.Thm_UnitaryProducts_PaperProof_ad_power_arbitrary_eigenbasis_entry
public import Theorems.hex_a2.hex_d8.Thm_UnitaryProducts_Corrector_summable_norm_positiveFrameSeries
public import Theorems.hex_35.hex_ee.Thm_UnitaryProducts_PaperProof_frameMult_positive_power_series
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
public import Theorems.hex_99.hex_e9.Thm_UnitaryProducts_Prose_frameOp_eq_positive_series
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (E : 𝕄) (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ)))
    (hev : ∀ p q, |ev p - ev q| < 2 * π) (p q : Fin d) :
    (star (U : 𝕄) * frameOp Ω E * (U : 𝕄)) p q =
      (frameMult (ev p - ev q) : ℂ) * (star (U : 𝕄) * E * (U : 𝕄)) p q := by
  have ha : ‖adL Ω‖ < 2 * π := by
    exact (show ‖adL Ω‖ ≤ w by simpa using ad_power_norm_le hΩ hwidth 1).trans_lt hw
  let c : ℕ → ℝ := frameCoeff
  have hpos : Summable (fun n ↦ (c n : ℂ) • adL Ω ^ n) :=
    (summable_norm_positiveFrameSeries (adL Ω) ha).of_norm
  have hsE := (ContinuousLinearMap.apply ℂ 𝕄 E).summable hpos
  have he := ((entryCLM p q).comp
    (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star (U : 𝕄)) (U : 𝕄))).map_tsum hsE
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.apply_apply,
    show ∀ X : 𝕄, entryCLM p q X = X p q from fun _ ↦ rfl] at he
  rw [UnitaryProducts.Prose.frameOp_eq_positive_series Ω E ha,
    frameMult_positive_power_series (hev p q), Complex.ofReal_tsum, ← tsum_mul_right]
  change _ = ∑' n, ((c n * (ev p - ev q) ^ n : ℝ) : ℂ) * _
  erw [he]
  apply tsum_congr
  intro n
  simp only [ContinuousLinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [ad_power_arbitrary_eigenbasis_entry Ω E U ev hdiag]
  ring
end UnitaryProducts.PaperProof
