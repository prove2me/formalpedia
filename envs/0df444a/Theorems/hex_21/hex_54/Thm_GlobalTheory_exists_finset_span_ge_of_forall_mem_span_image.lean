-- Prove2me | Theorems.hex_21.hex_54.Thm_GlobalTheory_exists_finset_span_ge_of_forall_mem_span_image
-- name    : GlobalTheory.exists_finset_span_ge_of_forall_mem_span_image
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:27.211502+00:00
-- url     : https://prove2.me/theorems/2154618b-4d00-54e0-957c-8010f63fdf09
-- title:
--   Global Theory: exists finset span ge of forall mem span image
-- statement:
--   The Global Theory construction uses the exists finset span ge of forall mem span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocalizationAndCompletion.lean#L6-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocalizationAndCompletion.lean#L6-L15

import Mathlib
import Definitions.hex_ca.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_finset_span_ge_of_forall_mem_span_image {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (g : N → M) (G : Finset M) (h : ∀ y : M, ∃ S : Finset N, y ∈ Submodule.span R (g '' (S : Set N))) :
    ∃ S : Finset N, Submodule.span R (G : Set M) ≤ Submodule.span R (g '' (S : Set N)) := by sorry
