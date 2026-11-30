-- Prove2me | Theorems.hex_0d.hex_4b.Thm_ReciprocityTheory_AnForm_P_llw_psh_chart
-- name    : ReciprocityTheory.AnForm.P.llw_psh_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:55:19.364519+00:00
-- url     : https://prove2.me/theorems/0d4b9fa1-aefa-5153-a70d-a96ef69cbd1f
-- title:
--   P: llw psh chart
-- statement:
--   The P construction uses the llw psh chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L205-L216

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

theorem ReciprocityTheory.AnForm.P.llw_psh_chart (x : OnePoint ℂ) (j : Fin 2) (y : Fin 1 → ℂ)
    (hy : y ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x)
    (hyj : j = 1 → y 0 ≠ 0) (v : Fin 1 → ℂ) :
    0 ≤ levi (fun w => fsPot.φ x ((p1.chart j).symm w) + llw ((p1.chart j).symm w)) y v := by sorry
