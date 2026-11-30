-- Prove2me | Theorems.hex_40.hex_69.Thm_GlobalTheory_T_isReduced_field_tensor_int_finite_reduced
-- name    : GlobalTheory.T.isReduced_field_tensor_int_finite_reduced
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:40:42.877654+00:00
-- url     : https://prove2.me/theorems/40698d5a-cf49-4abe-81af-c1cbbcb7d015
-- title:
--   T: is Reduced field tensor int finite reduced
-- statement:
--   The T construction uses the is Reduced field tensor int finite reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReducedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReducedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReduced
import Mathlib
import Definitions.hex_82.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isReduced_field_tensor_int_finite_reduced : ∀ (A : Type) [CommRing A] [Finite A] [IsReduced A] (k : Type) [Field k], IsReduced (k ⊗[ℤ] A) := by sorry
