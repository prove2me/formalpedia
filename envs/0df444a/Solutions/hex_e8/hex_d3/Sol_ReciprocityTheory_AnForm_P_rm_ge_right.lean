-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.rm_ge_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:16:33.12244+00:00
-- url     : https://prove2.me/submissions/b346c14d-0516-4125-b32a-37b4500e90ec

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_85.hex_48.Thm_ReciprocityTheory_AnForm_A_regMax_ge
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
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.A
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (η a b : ℝ) : b ≤ regMax η ![a, b] :=
  le_trans (by simpa using le_tmax ![a, b] 1) (regMax_ge η _)
end ReciprocityTheory.AnForm.P
