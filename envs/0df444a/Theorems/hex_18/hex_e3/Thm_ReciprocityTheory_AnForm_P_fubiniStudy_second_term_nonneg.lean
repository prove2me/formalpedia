-- Prove2me | Theorems.hex_18.hex_e3.Thm_ReciprocityTheory_AnForm_P_fubiniStudy_second_term_nonneg
-- name    : ReciprocityTheory.AnForm.P.fubiniStudy_second_term_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:07:57.542812+00:00
-- url     : https://prove2.me/theorems/18e3b9dc-0794-5f13-a52d-85c5d0c401ac
-- title:
--   P: fubini Study second term nonneg
-- statement:
--   The P construction uses the fubini Study second term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineSecondChartSymmOfNe.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineSecondChartSymmOfNe.lean#L26-L28

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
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

theorem ReciprocityTheory.AnForm.P.fubiniStudy_second_term_nonneg {q : ℝ} (hq : 0 < q) : 0 ≤ fubiniStudyProfileInv q := by sorry
