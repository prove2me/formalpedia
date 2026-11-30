-- Prove2me | Theorems.hex_04.hex_30.Thm_UpperTheory_exists_twistedTrace_eq_one_of_residueFrobenius
-- name    : UpperTheory.exists_twistedTrace_eq_one_of_residueFrobenius
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:31.849165+00:00
-- url     : https://prove2.me/theorems/0430816b-a5d5-4c5e-8aec-c4d7d70832fa
-- title:
--   Upper Theory: exists twisted Trace eq one of residue Frobenius
-- statement:
--   The Upper Theory construction uses the exists twisted Trace eq one of residue Frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusTwistedNorms/ExistsTwistedTraceEqOneOfResidueFrobenius.lean#L5-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusTwistedNorms/ExistsTwistedTraceEqOneOfResidueFrobenius.lean#L5-L69

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicArithmetic_FrobeniusTwistedNorms_ExistsTwistedTraceEqOneOfResidueFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.exists_twistedTrace_eq_one_of_residueFrobenius :
    ∀ (O F₀ F₁ : Type) [CommRing O] [Field F₀] [Fintype F₀] [Field F₁] [Fintype F₁] [Algebra F₀ F₁] (r : O →+* F₁) (σ : O ≃+* O) (sb : F₁ ≃ₐ[F₀] F₁), Function.Surjective r → (∀ x, r x ≠ 0 → IsUnit x) → (∀ x, r (σ x) = sb (r x)) → (∀ z, sb z = z ^ Fintype.card F₀) → (∀ x, σ^[Module.finrank F₀ F₁] x = x) → ∃ a : O, ∑ i ∈ Finset.range (Module.finrank F₀ F₁), σ^[i] a = 1 := by sorry
