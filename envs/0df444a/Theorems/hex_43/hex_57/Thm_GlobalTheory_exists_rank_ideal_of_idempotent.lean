-- Prove2me | Theorems.hex_43.hex_57.Thm_GlobalTheory_exists_rank_ideal_of_idempotent
-- name    : GlobalTheory.exists_rank_ideal_of_idempotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:07.219833+00:00
-- url     : https://prove2.me/theorems/43572ade-2687-56d8-9591-a6554955cc72
-- title:
--   Global Theory: exists rank ideal of idempotent
-- statement:
--   The Global Theory construction uses the exists rank ideal of idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankIdealOfIdempotent.lean#L12-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankIdealOfIdempotent.lean#L12-L74

import Mathlib
import Definitions.hex_c7.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankIdealOfIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.exists_rank_ideal_of_idempotent : ∀ (A : Type) [CommRing A] (I : Type) [Fintype I] (n : ℕ) (P : I → Matrix (Fin n) (Fin n) A),
    (∀ i, P i * P i = P i) → ∀ (m : ℕ), ∃ x : A, ∀ (T : Type) [CommRing T] (f : A →+* T),
      ((∀ (k : Type) [Field k] [IsAlgClosed k] (h : T →+* k) (i : I),
          Module.rankAtStalk (LinearMap.range (P i).mulVecLin)
            (⟨RingHom.ker (h.comp f), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) = m) ↔ f x = 0) := by sorry
