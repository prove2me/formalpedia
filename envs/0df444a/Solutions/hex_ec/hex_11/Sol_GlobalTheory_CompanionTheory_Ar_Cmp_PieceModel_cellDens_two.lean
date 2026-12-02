-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.cellDens_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:28:18.69789+00:00
-- url     : https://prove2.me/submissions/e5a99cc3-8516-4872-b17c-5899cb1f1cd5

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
import Theorems.hex_d4.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_one
import Theorems.hex_bd.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_zero
import Theorems.hex_80.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_gram_frame_zero
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_one
import Theorems.hex_f5.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.PB.LineModel
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
theorem _root_.solution (j : ℕ) (q : LowEnt Unit 2 ≃ Fin 1) (z : Fin 1 → ℂ)
    (h : sigForm 2 j 0 + sigForm 2 j 1 * ‖z 0‖ ^ 2 ≠ 0) :
    cellDens j q z = ((sigForm 2 j 0 + sigForm 2 j 1 * ‖z 0‖ ^ 2) ^ 2)⁻¹ := by
  have e : (!![1, 0; z 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = frame () ((z 0 : ℂ) : OnePoint ℂ) := rfl
  have h0 : gramLog (sigForm 2 j) 0 (frame () ((z 0 : ℂ) : OnePoint ℂ)) = 0 := by
    rw [gramLog, det_head_zero]; simp
  have h1 : gramLog (sigForm 2 j) 1 (frame () ((z 0 : ℂ) : OnePoint ℂ)) =
      (1 / 2) * Real.log (sigForm 2 j 0 + sigForm 2 j 1 * ‖z 0‖ ^ 2) := by
    rw [gramLog, det_head_one, gram_frame_zero, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]; rfl
  simp only [cellDens, lowMat_two, e, Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one,
    Fin.prod_univ_two, Fin.val_zero, Fin.val_one, h0, h1]
  have hp : 0 < (sigForm 2 j 0 + sigForm 2 j 1 * ‖z 0‖ ^ 2) ^ 2 := by positivity
  rw [← Real.exp_log hp, ← Real.exp_neg, Real.log_pow, ← Real.exp_add]
  congr 1; push_cast; ring
end GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
