-- Prove2me | Theorems.hex_11.hex_38.Thm_GlobalTheory_T_field_size_sup_add
-- name    : GlobalTheory.T.field_size_sup_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:58.171256+00:00
-- url     : https://prove2.me/theorems/113872b7-c09a-51d9-bdcd-88d7dd63086e
-- title:
--   T: field size sup add
-- statement:
--   The T construction uses the field size sup add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeSupAddStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeSupAddStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_d4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAddStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.field_size_sup_add : ∀ (F F' : IntermediateField ℚ ℂ) (a b a' b' : ℝ), Sz F a b → Sz F' a' b' → Sz (F ⊔ F') (a + a') (b + b') := by sorry
