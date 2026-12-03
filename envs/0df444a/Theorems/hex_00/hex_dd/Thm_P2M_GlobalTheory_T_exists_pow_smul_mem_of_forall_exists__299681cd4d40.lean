-- Prove2me | Theorems.hex_00.hex_dd.Thm_P2M_GlobalTheory_T_exists_pow_smul_mem_of_forall_exists__299681cd4d40
-- name    : P2M_GlobalTheory_T_exists_pow_smul_mem_of_forall_exists__299681cd4d40
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:20:43.36371+00:00
-- url     : https://prove2.me/theorems/00ddf6d1-ee9d-5ecb-9372-ccfb130e2683
-- title:
--   P2 M Global Theory T exists pow smul mem of forall exists  299681cd4d40: P2 M Global Theory T exists pow smul mem of forall exists  299681cd4d40
-- statement:
--   The P2 M Global Theory T exists pow smul mem of forall exists  299681cd4d40 construction uses the P2 M Global Theory T exists pow smul mem of forall exists  299681cd4d40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSmulMemOfForallExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSmulMemOfForallExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfForallExists
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfForallExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_pow_smul_mem_of_forall_exists__299681cd4d40 : ∀ (S : Type) [CommRing S] (I : Ideal S) (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] (N : Submodule S M), (∀ y : M, ∃ k : ℕ, ∀ a ∈ I ^ k, a • y ∈ N) → ∃ k : ℕ, ∀ a ∈ I ^ k, ∀ y : M, a • y ∈ N := by sorry

alias «GlobalTheory».«T».«exists_pow_smul_mem_of_forall_exists'» := P2M_GlobalTheory_T_exists_pow_smul_mem_of_forall_exists__299681cd4d40
