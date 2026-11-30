-- Prove2me | Theorems.hex_15.hex_f8.Thm_P2M_GroundTheory_FunctionField_Repartition_mul_one__f0c3c6d00c21
-- name    : P2M_GroundTheory_FunctionField_Repartition_mul_one__f0c3c6d00c21
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:37.992205+00:00
-- url     : https://prove2.me/theorems/15f89379-6416-5ae6-be47-920725115a07
-- title:
--   P2 M Ground Theory Function Field Repartition mul one  f0c3c6d00c21: P2 M Ground Theory Function Field Repartition mul one  f0c3c6d00c21
-- statement:
--   The P2 M Ground Theory Function Field Repartition mul one  f0c3c6d00c21 construction uses the P2 M Ground Theory Function Field Repartition mul one  f0c3c6d00c21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Repartition.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Repartition.lean#L161-L162

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open GroundTheory.FunctionField.Repartition

theorem P2M_GroundTheory_FunctionField_Repartition_mul_one__f0c3c6d00c21 (a : Repartition k K) : mul (1 : K) a = a := by sorry

alias «GroundTheory».«FunctionField».«Repartition».«mul_one'» := P2M_GroundTheory_FunctionField_Repartition_mul_one__f0c3c6d00c21
