-- Prove2me | Theorems.hex_1b.hex_f0.Thm_GlobalTheory_span_powers_of_uniformizer_of_nilpotent
-- name    : GlobalTheory.span_powers_of_uniformizer_of_nilpotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:19.631884+00:00
-- url     : https://prove2.me/theorems/1bf07081-2e83-419c-91b1-4bed6f3a11b6
-- title:
--   Global Theory: span powers of uniformizer of nilpotent
-- statement:
--   The Global Theory construction uses the span powers of uniformizer of nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanPowersOfUniformizerOfNilpotent.lean#L6-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanPowersOfUniformizerOfNilpotent.lean#L6-L63

import Mathlib
import Definitions.hex_a5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanPowersOfUniformizerOfNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.span_powers_of_uniformizer_of_nilpotent :
    ∀ (C B : Type) [CommRing C] [CommRing B] (φ : C →+* B) (π : B) (L : C) (e m : ℕ),
      (∀ x : B, ∃ y : C, x - φ y ∈ Ideal.span {π}) → π ^ e ∈ Ideal.span {φ L} → φ L ^ m = 0 →
      ∀ x : B, ∃ c : Fin e → C, x = ∑ j, φ (c j) * π ^ (j : ℕ) := by sorry
