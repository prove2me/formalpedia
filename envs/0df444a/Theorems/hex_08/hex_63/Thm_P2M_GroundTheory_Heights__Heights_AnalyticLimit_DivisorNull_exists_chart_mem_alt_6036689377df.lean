-- Prove2me | Theorems.hex_08.hex_63.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_exists_chart_mem_alt_6036689377df
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_exists_chart_mem_alt_6036689377df
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:02:48.964902+00:00
-- url     : https://prove2.me/theorems/08630232-6d8f-412f-86fd-b47fd20358a0
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null exists chart mem alt 6036689377df: P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null exists chart mem alt 6036689377df
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null exists chart mem alt 6036689377df construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Divisor Null exists chart mem alt 6036689377df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PDivisorNull.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PDivisorNull.lean#L14-L17

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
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
open Metric
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_exists_chart_mem_alt_6036689377df {A : FinHolAtlas D X} (R : RegChartData A) (x : X) :
    ∃ j, x ∈ (R.ψ j).source ∧ R.ψ j x ∈ R.W j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«DivisorNull».«exists_chart_mem_alt» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_exists_chart_mem_alt_6036689377df
