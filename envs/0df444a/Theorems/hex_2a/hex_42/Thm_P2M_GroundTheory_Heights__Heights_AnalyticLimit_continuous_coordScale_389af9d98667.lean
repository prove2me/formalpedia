-- Prove2me | Theorems.hex_2a.hex_42.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_coordScale_389af9d98667
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_coordScale_389af9d98667
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:49.871319+00:00
-- url     : https://prove2.me/theorems/2a426909-f4b8-5b89-83ff-edf5f3d63165
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous coord Scale 389af9d98667: P2 M Ground Theory Heights  Heights Analytic Limit continuous coord Scale 389af9d98667
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous coord Scale 389af9d98667 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous coord Scale 389af9d98667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L69-L70

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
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
open Metric Set Filter Topology
open scoped Interval
noncomputable section
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_coordScale_389af9d98667 (i : Fin D) : Continuous (coordScale (D := D) i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuous_coordScale» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_coordScale_389af9d98667
