-- Prove2me | Theorems.hex_43.hex_3d.Thm_ReciprocityTheory_AnForm_P_chartV_iff
-- name    : ReciprocityTheory.AnForm.P.chartV_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:33:22.055289+00:00
-- url     : https://prove2.me/theorems/433d7c14-759c-5760-85cf-3afd2ce0efdd
-- title:
--   P: chart V iff
-- statement:
--   The P construction uses the chart V iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L68-L71

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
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

theorem ReciprocityTheory.AnForm.P.chartV_iff (j : Fin 2) (w : Fin 1 → ℂ) :
    w ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ ↔ (j = 1 → w 0 ≠ 0) := by sorry
