-- Prove2me | Theorems.hex_21.hex_74.Thm_ReciprocityTheory_AnForm_P_llw_smoothOn_chart
-- name    : ReciprocityTheory.AnForm.P.llw_smoothOn_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:55:52.283192+00:00
-- url     : https://prove2.me/theorems/21747850-e060-4b2a-93ec-4a546c47c419
-- title:
--   P: llw smooth On chart
-- statement:
--   The P construction uses the llw smooth On chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L218-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L218-L224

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

theorem ReciprocityTheory.AnForm.P.llw_smoothOn_chart (j : Fin 2) :
    ContDiffOn ℝ ∞ (llw ∘ (p1.chart j).symm)
      ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ) := by sorry
