-- Prove2me | Theorems.hex_43.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_FSInv_measurable_lineOf_fe8aef0ef799
-- name    : P2M_GroundTheory_Heights__Heights_FSInv_measurable_lineOf_fe8aef0ef799
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:55.271567+00:00
-- url     : https://prove2.me/theorems/43ed19a4-a3b9-5c98-9b41-c873b5250a2b
-- title:
--   P2 M Ground Theory Heights  Heights FSInv measurable line Of fe8aef0ef799: P2 M Ground Theory Heights  Heights FSInv measurable line Of fe8aef0ef799
-- statement:
--   The P2 M Ground Theory Heights  Heights FSInv measurable line Of fe8aef0ef799 construction uses the P2 M Ground Theory Heights  Heights FSInv measurable line Of fe8aef0ef799 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PAmbChart.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PAmbChart.lean#L18-L27

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_19.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ENNReal
open MeasureTheory Set
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_FSInv_measurable_lineOf_fe8aef0ef799 : Measurable (lineOf (N := N)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FSInv».«measurable_lineOf» := P2M_GroundTheory_Heights__Heights_FSInv_measurable_lineOf_fe8aef0ef799
