-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.rm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:49:15.19819+00:00
-- url     : https://prove2.me/submissions/3fe0168e-0859-4e92-8464-3842111c0807

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_b5.hex_b5.Thm_ReciprocityTheory_AnForm_A_regMax_le
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_22.hex_6a.Thm_ReciprocityTheory_AnForm_P_finset_fin_two_eq_cases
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
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.A
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {η a b m : ℝ} (hη : 0 ≤ η) (ha : a ≤ m) (hb : b ≤ m) :
    regMax η ![a, b] ≤ m + η / 2 := by
  have : tmax ![a, b] ≤ m := tmax_le (fun i => by rcases finset_fin_two_eq_cases i with rfl | rfl <;> simpa)
  linarith [regMax_le hη ![a, b]]
end ReciprocityTheory.AnForm.P
