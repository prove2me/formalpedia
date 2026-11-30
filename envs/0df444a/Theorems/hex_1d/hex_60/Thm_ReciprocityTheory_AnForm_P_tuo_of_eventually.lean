-- Prove2me | Theorems.hex_1d.hex_60.Thm_ReciprocityTheory_AnForm_P_tuo_of_eventually
-- name    : ReciprocityTheory.AnForm.P.tuo_of_eventually
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:54:52.720198+00:00
-- url     : https://prove2.me/theorems/1d6083a9-7331-4d7e-b92c-89c410a4f446
-- title:
--   P: tuo of eventually
-- statement:
--   The P construction uses the tuo of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineLogLogRegularized.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineLogLogRegularized.lean#L90-L96

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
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

theorem ReciprocityTheory.AnForm.P.tuo_of_eventually {α β : Type*} [UniformSpace β] {F : ℝ → α → β} {f : α → β}
    {p : Filter ℝ} {K : Set α} (h : ∀ᶠ t in p, ∀ y ∈ K, F t y = f y) :
    TendstoUniformlyOn F f p K := by sorry
