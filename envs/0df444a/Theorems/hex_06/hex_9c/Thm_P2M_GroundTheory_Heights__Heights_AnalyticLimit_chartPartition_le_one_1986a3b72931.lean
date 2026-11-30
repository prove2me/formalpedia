-- Prove2me | Theorems.hex_06.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_chartPartition_le_one_1986a3b72931
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_chartPartition_le_one_1986a3b72931
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:49:48.906524+00:00
-- url     : https://prove2.me/theorems/069c6aba-f803-4b82-8916-415572ba3ebf
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit chart Partition le one 1986a3b72931: P2 M Ground Theory Heights  Heights Analytic Limit chart Partition le one 1986a3b72931
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit chart Partition le one 1986a3b72931 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit chart Partition le one 1986a3b72931 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOnTargetOfMIntegrable.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOnTargetOfMIntegrable.lean#L12-L15

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_8a.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOnTargetOfMIntegrable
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot ChartPartition mInt MIntegrable integralWith locDens)
variable {e : ℕ} {X : Type*} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_chartPartition_le_one_1986a3b72931 {A : FinHolAtlas e X} (P : ChartPartition A) (j : Fin A.n) (x : X) :
    P.χ j x ≤ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«chartPartition_le_one» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_chartPartition_le_one_1986a3b72931
