-- Prove2me | Theorems.hex_29.hex_7b.Thm_P2M_GlobalTheory_T_exists_separability_element_of_trace_nondegenerate__985f8eb088d5
-- name    : P2M_GlobalTheory_T_exists_separability_element_of_trace_nondegenerate__985f8eb088d5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:51:38.208702+00:00
-- url     : https://prove2.me/theorems/297bc091-c86c-4133-b21b-ae3de0cbe985
-- title:
--   P2 M Global Theory T exists separability element of trace nondegenerate  985f8eb088d5: P2 M Global Theory T exists separability element of trace nondegenerate  985f8eb088d5
-- statement:
--   The P2 M Global Theory T exists separability element of trace nondegenerate  985f8eb088d5 construction uses the P2 M Global Theory T exists separability element of trace nondegenerate  985f8eb088d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerateStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerateStatement.lean#L7-L8

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Mathlib
import Definitions.hex_56.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerateStatement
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

theorem P2M_GlobalTheory_T_exists_separability_element_of_trace_nondegenerate__985f8eb088d5 : ∀ (A : Type) [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A], (∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0) → ∃ (N : ℤ) (k : ℕ) (x y : Fin k → A), N ≠ 0 ∧ ∑ j, x j * y j = (N : A) ∧ ∀ c : A, ∑ j, (c * x j) ⊗ₜ[ℤ] y j = ∑ j, x j ⊗ₜ[ℤ] (y j * c) := by sorry

alias «GlobalTheory».«T».«exists_separability_element_of_trace_nondegenerate'» := P2M_GlobalTheory_T_exists_separability_element_of_trace_nondegenerate__985f8eb088d5
