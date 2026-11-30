-- Prove2me | Theorems.hex_43.hex_ef.Thm_GlobalTheory_T_surjective_of_injective_of_trace_eq_of_smul_mem_range
-- name    : GlobalTheory.T.surjective_of_injective_of_trace_eq_of_smul_mem_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:38:15.947801+00:00
-- url     : https://prove2.me/theorems/43ef8b3a-801c-4ed5-ae48-d4badcdfba27
-- title:
--   T: surjective of injective of trace eq of smul mem range
-- statement:
--   The T construction uses the surjective of injective of trace eq of smul mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfTraceOfSmulMemRangeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfTraceOfSmulMemRangeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfTraceOfSmulMemRange
import Mathlib
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrIsUnit
import Definitions.hex_a7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfTraceOfSmulMemRangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.surjective_of_injective_of_trace_eq_of_smul_mem_range : ∀ (S A B : Type) [CommRing S] [IsLocalRing S] [IsDomain S] [CommRing A] [Algebra S A] [Module.Free S A] [Module.Finite S A] [Algebra.Etale S A] [CommRing B] [Algebra S B] [Module.Free S B] [Module.Finite S B] [Algebra.Etale S B] (φ : A →ₐ[S] B), Function.Injective φ → ∀ s : S, s ≠ 0 → (∀ b : B, s • b ∈ φ.range) → (∀ x : A, Algebra.trace S B (φ x) = Algebra.trace S A x) → Function.Surjective φ := by sorry
