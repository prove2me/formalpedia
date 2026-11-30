-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_abs_le_60856d67e7a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:27.185655+00:00
-- url     : https://prove2.me/submissions/cf6333a9-7508-47ab-aee2-996593ef7fa0

import Mathlib
import Definitions.hex_47.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFsLogIntegrable
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_9a.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLogIntegrable
import Theorems.hex_68.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_linEval_eq_one_bf39a1915650
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9e.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_dualNorm_pos_3da77c812dcb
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets Filter
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLogIntegrableProof
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.SliceLogIntegrableProof
theorem _root_.solution (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)} {u ℓ x : Fin n → ℂ}
    (hx : x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1})) :
    |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| ≤ |fsLog h u x| + |fsLog h ℓ x| := by
  have hℓ := linEval_eq_one hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [linEval] at hℓ
  have hd := (h.dualNorm_pos hx0).ne'
  have hfℓ : fsLog h ℓ x = -Real.log (h.dualNorm x) := by
    show Real.log (‖linEval ℓ x‖ / h.dualNorm x) = _
    rw [hℓ, norm_one, one_div, Real.log_inv]
  by_cases hu : linEval u x = 0
  · rw [hu, norm_zero, Real.log_zero, sub_zero, hfℓ, abs_neg]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · have hfu : fsLog h u x = Real.log ‖linEval u x‖ - Real.log (h.dualNorm x) := by
      show Real.log (‖linEval u x‖ / h.dualNorm x) = _
      rw [Real.log_div (norm_ne_zero_iff.mpr hu) hd]
    rw [hfu, abs_sub_comm]
    exact le_add_of_nonneg_right (abs_nonneg _)
end GroundTheory.Heights₂.Heights.SliceLogIntegrableProof
