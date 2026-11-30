-- Prove2me | Theorems.hex_0a.hex_6a.Thm_GlobalTheory_ringHom_exists_generator_of_finite_range
-- name    : GlobalTheory.ringHom_exists_generator_of_finite_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:59.436922+00:00
-- url     : https://prove2.me/theorems/0a6a6919-e239-4a88-9a32-f97550c9e850
-- title:
--   Global Theory: ring Hom exists generator of finite range
-- statement:
--   The Global Theory construction uses the ring Hom exists generator of finite range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L66-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteInt.lean#L66-L89

import Mathlib
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.ringHom_exists_generator_of_finite_range {k : Type} [Field k] {C : Type} [CommRing C]
    (χ₀ : C →+* k) [Finite χ₀.range] :
    ∃ g : C, χ₀ g ≠ 0 ∧ ∀ b, χ₀ b ≠ 0 → ∃ n : ℕ, χ₀ b = χ₀ g ^ n := by sorry
