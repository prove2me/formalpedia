-- Prove2me | Theorems.hex_24.hex_7b.Thm_ReciprocityTheory_AnForm_P_eps_mono
-- name    : ReciprocityTheory.AnForm.P.eps_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:56:41.398103+00:00
-- url     : https://prove2.me/theorems/247b9036-ba92-4bcd-a7fb-45dbed0311b9
-- title:
--   P: eps mono
-- statement:
--   The P construction uses the eps mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineSecondChartSymmOfNe.lean#L309-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineSecondChartSymmOfNe.lean#L309-L317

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

theorem ReciprocityTheory.AnForm.P.eps_mono {t t' : ℝ} (ht : 0 < t) (htt' : t ≤ t')
    (ht0 : t' ≤ Real.exp (-Real.exp (Real.exp 1))) : epsT 1 t ≤ epsT 1 t' := by sorry
