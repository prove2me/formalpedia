-- Prove2me | Theorems.hex_3a.hex_63.Thm_ReciprocityTheory_AnForm_P_llT_ne
-- name    : ReciprocityTheory.AnForm.P.llT_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:34:45.381669+00:00
-- url     : https://prove2.me/theorems/3a639486-71c3-4059-ac8e-8095084b9b7f
-- title:
--   P: ll T ne
-- statement:
--   The P construction uses the ll T ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L52-L54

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

theorem ReciprocityTheory.AnForm.P.llT_ne (t : ℝ) {y : OnePoint ℂ} (hy : y ≠ OnePoint.infty) :
    llT t y = ReciprocityTheory.AnForm.A.regMax (epsT 1 t) ![llw y, -Real.log (Real.log (1 / t))] := by sorry
