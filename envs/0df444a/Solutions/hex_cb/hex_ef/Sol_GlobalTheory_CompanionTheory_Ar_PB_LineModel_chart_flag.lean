-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.LineModel.chart_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:19:27.013743+00:00
-- url     : https://prove2.me/submissions/3695a992-a554-44df-a783-fa547f600c96

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Theorems.hex_bd.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_zero
import Theorems.hex_d4.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_one
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_two
import Theorems.hex_80.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_gram_frame_zero
import Theorems.hex_8a.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_frame
import Theorems.hex_ab.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_gram_frame
import Theorems.hex_8a.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_holo_frame
import Theorems.hex_a9.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_flagTh_zero
import Theorems.hex_56.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_flagTh_one
import Theorems.hex_a8.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_PB_inFlagDomain_one
import Theorems.hex_62.hex_14.Thm_P2M_ReciprocityTheory_AnForm_M_fsPot___coe_5dad99c71fe1
import Theorems.hex_28.hex_35.Thm_ReciprocityTheory_AnForm_M_holoOn_const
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.LineModel
theorem _root_.solution (z : ℂ) :
    IsPeriodChart p1 2 sysFlag.potH (z : OnePoint ℂ) (Set.range ((↑) : ℂ → OnePoint ℂ)) frame := by
  refine ⟨OnePoint.isOpen_range_coe, ⟨z, rfl⟩, holo_frame subset_rfl, fun τ y _ => ⟨?_, ?_⟩, ?_⟩
  · rw [det_frame]; exact isUnit_one
  · have := (inFlagDomain_one 2).2
    convert this using 1
    haveI : IsEmpty {a : Fin 2 // (a : ℕ) < 2 - 2} := ⟨fun a => by have := a.2; omega⟩
    ext i; exact isEmptyElim i
  · rintro ⟨⟨⟩, i⟩
    refine ⟨fun _ => 0, holoOn_const _ 0, fun y _ => ?_⟩
    fin_cases i
    · show (flagTh ((), 0)).φ z y + 0 = gramLog (sigForm 2 2) 1 (frame () y) - gramLog (sigForm 2 2) 0 (frame () y) + 0
      rw [flagTh_zero, fsPot_φ_coe, gramLog, gramLog, det_head_zero, det_head_one, gram_frame_zero, Complex.norm_real]
      have : (0 : ℝ) ≤ 1 + ‖crd0 y‖ ^ 2 := by positivity
      simp [sigForm]
    · show (flagTh ((), 1)).φ z y + 0 = gramLog (sigForm 2 2) 2 (frame () y) - gramLog (sigForm 2 2) 0 (frame () y) + 0
      rw [flagTh_one, gramLog, gramLog, det_head_zero, det_head_two, det_gram_frame]
      simp [sigForm, LocPot.ofFun]
end GlobalTheory.CompanionTheory.Ar.PB.LineModel
