-- Prove2me | Theorems.hex_22.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_dim_zero_7af5e4d95d0d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_dim_zero_7af5e4d95d0d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:18.788284+00:00
-- url     : https://prove2.me/theorems/223d5ffb-298e-5748-9f27-91d3b518118e
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound dim zero 7af5e4d95d0d: P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound dim zero 7af5e4d95d0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound dim zero 7af5e4d95d0d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound dim zero 7af5e4d95d0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailDimZero.lean#L10-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailDimZero.lean#L10-L89

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d4.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailDimZero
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
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot ChartPartition mInt integralWith locDens)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_dim_zero_7af5e4d95d0d {X : Type} [TopologicalSpace X] (A : FinHolAtlas 0 X) (Yo : Set X)
    (r : X → ℝ) (T : Fin 0 → LocPot X) : ∃ CE : ℝ, TailLogBound A Yo r T CE := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«tailLogBound_dim_zero» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_dim_zero_7af5e4d95d0d
