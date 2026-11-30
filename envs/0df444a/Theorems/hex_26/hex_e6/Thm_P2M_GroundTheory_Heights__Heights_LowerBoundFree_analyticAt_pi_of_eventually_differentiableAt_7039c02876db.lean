-- Prove2me | Theorems.hex_26.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_pi_of_eventually_differentiableAt_7039c02876db
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_pi_of_eventually_differentiableAt_7039c02876db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:50.984718+00:00
-- url     : https://prove2.me/theorems/26e686e4-8346-5a15-8f37-33b5904bb6a4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free analytic At pi of eventually differentiable At 7039c02876db: P2 M Ground Theory Heights  Heights Lower Bound Free analytic At pi of eventually diff
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free analytic At pi of eventually differentiable At 7039c02876db construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free analytic At pi of eventually differentiable At 7039c02876db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuSheetLeviNonneg.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuSheetLeviNonneg.lean#L18-L22

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_ba.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRefAlongSheet
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_31.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuSheetLeviNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_pi_of_eventually_differentiableAt_7039c02876db {d m : ℕ} {f : (Fin d → ℂ) → Fin m → ℂ} {y : Fin d → ℂ}
    (h : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ f y') : AnalyticAt ℂ f y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«analyticAt_pi_of_eventually_differentiableAt» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_analyticAt_pi_of_eventually_differentiableAt_7039c02876db
