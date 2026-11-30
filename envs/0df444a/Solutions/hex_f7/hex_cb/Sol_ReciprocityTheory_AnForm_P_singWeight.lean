-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.singWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:35:32.434866+00:00
-- url     : https://prove2.me/submissions/8e2930d7-51e9-4d6f-8e1c-bed0cc4ca510

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_43.hex_3d.Thm_ReciprocityTheory_AnForm_P_chartV_iff
import Theorems.hex_0d.hex_4b.Thm_ReciprocityTheory_AnForm_P_llw_psh_chart
import Theorems.hex_21.hex_74.Thm_ReciprocityTheory_AnForm_P_llw_smoothOn_chart
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential
import Theorems.hex_0a.hex_1b.Thm_ReciprocityTheory_AnForm_P_projectiveLineLogLog_le_neg_one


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
theorem _root_.solution : IsSingWeight p1 fsPot projectiveLinePairSection fsPot llw 1 := by
  refine ⟨projLine_isSmoothPotential, fun j => llw_smoothOn_chart j, ?_, fun y _ => ⟨?_, ?_⟩⟩
  · intro x j y hy v
    exact llw_psh_chart x j y ⟨hy.1, hy.2.1.1⟩ ((chartV_iff j y).1 ⟨hy.1, hy.2.2⟩) v
  · rw [llw]; linarith
  · linarith [projectiveLineLogLog_le_neg_one y]
end ReciprocityTheory.AnForm.P
