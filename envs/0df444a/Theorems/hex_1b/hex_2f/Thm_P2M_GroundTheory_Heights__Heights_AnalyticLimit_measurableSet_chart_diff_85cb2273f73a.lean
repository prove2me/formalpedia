-- Prove2me | Theorems.hex_1b.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_diff_85cb2273f73a
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_diff_85cb2273f73a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:22.359557+00:00
-- url     : https://prove2.me/theorems/1b2fb4ce-1f5f-442d-a640-feb754d1539b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart diff 85cb2273f73a: P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart diff 85cb2273f73a
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart diff 85cb2273f73a construction uses the P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart diff 85cb2273f73a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L45-L56

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (hessC)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_diff_85cb2273f73a (A : FinHolAtlas D X) {S S' : Set X} (j : Fin A.n)
    (hS : MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S))
    (hS' : MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S')) :
    MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (S \ S')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«measurableSet_chart_diff» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_diff_85cb2273f73a
