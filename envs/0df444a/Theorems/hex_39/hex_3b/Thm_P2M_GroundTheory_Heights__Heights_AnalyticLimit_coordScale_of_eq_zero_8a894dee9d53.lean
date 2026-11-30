-- Prove2me | Theorems.hex_39.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_of_eq_zero_8a894dee9d53
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_of_eq_zero_8a894dee9d53
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:15:30.381546+00:00
-- url     : https://prove2.me/theorems/393b8cc4-a3df-5155-9e06-765e70f072d6
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit coord Scale of eq zero 8a894dee9d53: P2 M Ground Theory Heights  Heights Analytic Limit coord Scale of eq zero 8a894dee9d53
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit coord Scale of eq zero 8a894dee9d53 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit coord Scale of eq zero 8a894dee9d53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L27-L30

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_of_eq_zero_8a894dee9d53 (i : Fin D) (t : ℝ) {v : Fin D → ℂ} (hv : v i = 0) : coordScale i t v = v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«coordScale_of_eq_zero» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_of_eq_zero_8a894dee9d53
