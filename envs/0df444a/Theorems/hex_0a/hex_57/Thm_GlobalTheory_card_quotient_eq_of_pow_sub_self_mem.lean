-- Prove2me | Theorems.hex_0a.hex_57.Thm_GlobalTheory_card_quotient_eq_of_pow_sub_self_mem
-- name    : GlobalTheory.card_quotient_eq_of_pow_sub_self_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:54.340994+00:00
-- url     : https://prove2.me/theorems/0a57b691-5cad-45e4-b4bc-56cdb6df229c
-- title:
--   Global Theory: card quotient eq of pow sub self mem
-- statement:
--   The Global Theory construction uses the card quotient eq of pow sub self mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardQuotientEqOfPowSubSelfMem.lean#L6-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardQuotientEqOfPowSubSelfMem.lean#L6-L59

import Mathlib
import Definitions.hex_8d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotientEqOfPowSubSelfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory

theorem GlobalTheory.card_quotient_eq_of_pow_sub_self_mem : ∀ {R : Type} [CommRing R] (P : Ideal R) [P.IsMaximal] (q : ℕ) (ζ : R), 2 ≤ q → ζ ^ (q - 1) = 1 →
    (∀ j : ℕ, 0 < j → j < q - 1 → ζ ^ j - 1 ∉ P) → (∀ y : R, y ^ q - y ∈ P) → Nat.card (R ⧸ P) = q := by sorry
