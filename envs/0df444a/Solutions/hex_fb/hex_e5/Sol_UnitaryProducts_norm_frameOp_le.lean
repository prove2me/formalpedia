-- Prove2me | solution 1 for UnitaryProducts.norm_frameOp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:04.56674+00:00
-- url     : https://prove2.me/submissions/047b8c9b-3543-4dcb-9f86-fe92f7d6c9a9

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_d1.hex_b8.Thm_UnitaryProducts_Corrector_norm_positiveFrameSeries_le
public import Theorems.hex_f4.hex_1a.Thm_UnitaryProducts_norm_adL_apply_le


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] {h D : 𝕄} {c w : ℝ} (hw : w < 2 * π)
    (hwidth : ‖h - (c : ℂ) • 1‖ ≤ w / 2) : ‖frameOp h D‖ ≤ frameBound w * ‖D‖ := by
  have hA : ‖adL h‖ ≤ w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith [(norm_nonneg _).trans hwidth])
    intro E
    exact (norm_adL_apply_le h E (c : ℂ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg E))
  exact ((positiveFrameSeries (adL h)).le_opNorm D).trans
    (mul_le_mul_of_nonneg_right (norm_positiveFrameSeries_le hA hw) (norm_nonneg D))
end UnitaryProducts
