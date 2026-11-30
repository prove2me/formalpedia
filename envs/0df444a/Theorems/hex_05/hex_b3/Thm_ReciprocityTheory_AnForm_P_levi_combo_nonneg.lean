-- Prove2me | Theorems.hex_05.hex_b3.Thm_ReciprocityTheory_AnForm_P_levi_combo_nonneg
-- name    : ReciprocityTheory.AnForm.P.levi_combo_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:24:10.943331+00:00
-- url     : https://prove2.me/theorems/05b32e19-51cf-4c0f-9d95-f5841fb518ce
-- title:
--   P: levi combo nonneg
-- statement:
--   The P construction uses the levi combo nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineSecondChartSymmOfNe.lean#L81-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineSecondChartSymmOfNe.lean#L81-L118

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

theorem ReciprocityTheory.AnForm.P.levi_combo_nonneg {F : (Fin 1 → ℂ) → ℝ} {y : Fin 1 → ℂ} {a b : ℝ} (ha : 1 ≤ a)
    (k j : Fin 2) (hk : k = 1 → y 0 ≠ 0) (hj : j = 1 → y 0 ≠ 0)
    (hF : ∀ᶠ w in 𝓝 y, F w = a * fsGk k (fsQ w) + b - Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)))
    (v : Fin 1 → ℂ) : 0 ≤ levi F y v := by sorry
