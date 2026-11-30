-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.contDiffOn_llwChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:43.780313+00:00
-- url     : https://prove2.me/submissions/66c95198-1f00-44f6-857c-86671925de99

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_c3.hex_d2.Thm_ReciprocityTheory_AnForm_P_contDiffOn_fsGk
import Theorems.hex_a2.hex_70.Thm_ReciprocityTheory_AnForm_P_fsGk_fsQ_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => -Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)))
      {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0} :=
  ((contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_fsGk j))).log (fun w hw =>
    ne_of_gt (by have := fsGk_fsQ_nonneg j hw; have := Real.exp_pos 1; linarith))).neg
end ReciprocityTheory.AnForm.P
