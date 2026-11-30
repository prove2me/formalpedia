-- Prove2me | Theorems.hex_19.hex_a4.Thm_GlobalTheory_free_of_chain
-- name    : GlobalTheory.free_of_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:21.046275+00:00
-- url     : https://prove2.me/theorems/19a4add4-5e71-50ac-bb30-0bd92499b498
-- title:
--   Global Theory: free of chain
-- statement:
--   The Global Theory construction uses the free of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L494-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L494-L505

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem GlobalTheory.free_of_chain (F : ℕ → Submodule R M) (hF : Monotone F) (htop : ⨆ d, F d = ⊤)
    (h0 : Module.Free R (F 0))
    (h : ∀ d, Module.Free R (F (d + 1) ⧸ (F d).submoduleOf (F (d + 1)))) :
    Module.Free R M := by sorry
