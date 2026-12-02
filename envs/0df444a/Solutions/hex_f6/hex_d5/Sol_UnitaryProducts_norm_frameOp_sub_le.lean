-- Prove2me | solution 1 for UnitaryProducts.norm_frameOp_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:06.873397+00:00
-- url     : https://prove2.me/submissions/a20bd6bd-97fa-4fbd-9f87-51f43417d90b

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_d1.hex_b8.Thm_UnitaryProducts_Corrector_norm_positiveFrameSeries_le
public import Theorems.hex_01.hex_35.Thm_UnitaryProducts_Corrector_norm_positiveFrameSeries_sub_le
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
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
theorem _root_.solution [NeZero d] {h h' D D' : 𝕄} {c c' w : ℝ}
    (hw : w < 2 * π) (hwidth : ‖h - (c : ℂ) • 1‖ ≤ w / 2)
    (hwidth' : ‖h' - (c' : ℂ) • 1‖ ≤ w / 2) :
    ‖frameOp h D - frameOp h' D'‖ ≤
      frameBound w * ‖D - D'‖ + 2 * frameLip w * ‖D'‖ * ‖h - h'‖ := by
  have haw : ‖adL h‖ ≤ w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith [(norm_nonneg _).trans hwidth])
    intro E
    exact (norm_adL_apply_le h E (c : ℂ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg E))
  have ha'w : ‖adL h'‖ ≤ w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith [(norm_nonneg _).trans hwidth'])
    intro E
    exact (norm_adL_apply_le h' E (c' : ℂ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg E))
  have key : frameOp h D - frameOp h' D' = positiveFrameSeries (adL h) (D - D') +
      (positiveFrameSeries (adL h) - positiveFrameSeries (adL h')) D' := by
    simp only [frameOp, map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [key]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact ((positiveFrameSeries (adL h)).le_opNorm (D - D')).trans
      (mul_le_mul_of_nonneg_right (norm_positiveFrameSeries_le haw hw) (norm_nonneg _))
  · have hd : ‖adL h - adL h'‖ ≤ 2 * ‖h - h'‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro E
      have he : (adL h - adL h') E = adL (h - h') E := by
        simp only [ContinuousLinearMap.sub_apply, adL_apply, sub_mul, mul_sub]
        abel
      rw [he]
      simpa only [zero_smul, sub_zero] using norm_adL_apply_le (h - h') E 0
    have hL : ‖positiveFrameSeries (adL h) - positiveFrameSeries (adL h')‖ ≤
        frameLip w * (2 * ‖h - h'‖) :=
      (norm_positiveFrameSeries_sub_le (a := adL h) (b := adL h') haw ha'w hw).trans
        (mul_le_mul_of_nonneg_left hd
          (frameLip_nonneg (by linarith [(norm_nonneg _).trans hwidth])))
    rw [show 2 * frameLip w * ‖D'‖ * ‖h - h'‖ = frameLip w * (2 * ‖h - h'‖) * ‖D'‖ by ring]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
end UnitaryProducts
