-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.contDiffOn_fsGk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:49:10.094448+00:00
-- url     : https://prove2.me/submissions/fb892fd3-54ec-4d81-9c00-dd88d4592ec7

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_22.hex_6a.Thm_ReciprocityTheory_AnForm_P_finset_fin_two_eq_cases
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_d8.hex_13.Thm_ReciprocityTheory_AnForm_M_contDiffOn_fubiniStudyProfileInv_normSqFirst
import Theorems.hex_26.hex_6f.Thm_ReciprocityTheory_AnForm_M_contDiff_fubiniStudyProfile_normSqFirst
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => fsGk k (fsQ w)) {w : Fin 1 → ℂ | k = 1 → w 0 ≠ 0} := by
  rcases finset_fin_two_eq_cases k with rfl | rfl
  · simp only [fsGk_zero]
    exact contDiff_fubiniStudyProfile_normSqFirst.contDiffOn
  · simp only [fsGk_one]
    exact contDiffOn_fubiniStudyProfileInv_normSqFirst.mono fun w hw => by simpa using hw
end ReciprocityTheory.AnForm.P
