-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_unifiedFrameError_split_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:12.022804+00:00
-- url     : https://prove2.me/submissions/31c514af-92e9-4b14-a337-9be6b3631184

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_5f.hex_1f.Thm_UnitaryProducts_PaperProof_norm_unifiedFrameError_le
public import Theorems.hex_df.hex_6e.Thm_UnitaryProducts_PaperProof_norm_unifiedFrameError_commutator_le
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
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
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (D X B : 𝕄) (hdecomp : D = X + adL Ω B) :
    ‖unifiedFrameError Ω D D‖ ≤ 2 * frameLip w * ‖X‖ * ‖D‖ +
      4 * (frameBound w - frameBound 0) * ‖B‖ * ‖D‖ := by
  have ha : ‖I • adL Ω‖ < 2 * π := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (show ‖adL Ω‖ ≤ w by
      simpa only [pow_one] using ad_power_norm_le hΩ hwidth 1).trans_lt hw
  have he : unifiedFrameError Ω D D =
      unifiedFrameError Ω X D + unifiedFrameError Ω (adL Ω B) D := by
    conv_lhs => arg 2; rw [hdecomp]
    exact (unifiedFrameErrorLinearMap Ω D ha).map_add X (adL Ω B)
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_unifiedFrameError_le hΩ hw0 hw hwidth X D)
      (norm_unifiedFrameError_commutator_le hΩ hw0 hw hwidth B D))
end UnitaryProducts.PaperProof
