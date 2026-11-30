-- Prove2me | Theorems.hex_38.hex_06.Thm_ReciprocityTheory_AnForm_P_rm_eq_right
-- name    : ReciprocityTheory.AnForm.P.rm_eq_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:46:31.521349+00:00
-- url     : https://prove2.me/theorems/3806a793-e00a-498d-bc63-ae92dc4d22d9
-- title:
--   P: rm eq right
-- statement:
--   The P construction uses the rm eq right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L40-L45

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
open ReciprocityTheory.AnForm.A

theorem ReciprocityTheory.AnForm.P.rm_eq_right {η a b : ℝ} (hη : 0 ≤ η) (h : a + η ≤ b) : regMax η ![a, b] = b := by sorry
