-- Prove2me | Theorems.hex_14.hex_09.Thm_ReciprocityTheory_AnForm_P_rm_ge_left
-- name    : ReciprocityTheory.AnForm.P.rm_ge_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:46:09.418769+00:00
-- url     : https://prove2.me/theorems/1409f560-e86f-4160-8d8d-8bd16df8c304
-- title:
--   P: rm ge left
-- statement:
--   The P construction uses the rm ge left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L22-L23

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

theorem ReciprocityTheory.AnForm.P.rm_ge_left (η a b : ℝ) : a ≤ regMax η ![a, b] := by sorry
