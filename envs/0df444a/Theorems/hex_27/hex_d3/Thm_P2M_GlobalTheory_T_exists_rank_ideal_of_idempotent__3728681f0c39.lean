-- Prove2me | Theorems.hex_27.hex_d3.Thm_P2M_GlobalTheory_T_exists_rank_ideal_of_idempotent__3728681f0c39
-- name    : P2M_GlobalTheory_T_exists_rank_ideal_of_idempotent__3728681f0c39
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:51:31.794874+00:00
-- url     : https://prove2.me/theorems/27d3c67a-7e5d-4d3a-ab43-bb68e4da7a13
-- title:
--   P2 M Global Theory T exists rank ideal of idempotent  3728681f0c39: P2 M Global Theory T exists rank ideal of idempotent  3728681f0c39
-- statement:
--   The P2 M Global Theory T exists rank ideal of idempotent  3728681f0c39 construction uses the P2 M Global Theory T exists rank ideal of idempotent  3728681f0c39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankIdealOfIdempotentStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankIdealOfIdempotentStatement.lean#L6-L11

import Mathlib
import Definitions.hex_c7.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankIdealOfIdempotent
import Mathlib
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankIdealOfIdempotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_rank_ideal_of_idempotent__3728681f0c39 : ∀ (A : Type) [CommRing A] (I : Type) [Fintype I] (n : ℕ) (P : I → Matrix (Fin n) (Fin n) A),
    (∀ i, P i * P i = P i) → ∀ (m : ℕ), ∃ x : A, ∀ (T : Type) [CommRing T] (f : A →+* T),
      ((∀ (k : Type) [Field k] [IsAlgClosed k] (h : T →+* k) (i : I),
          Module.rankAtStalk (LinearMap.range (P i).mulVecLin)
            (⟨RingHom.ker (h.comp f), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) = m) ↔ f x = 0) := by sorry

alias «GlobalTheory».«T».«exists_rank_ideal_of_idempotent'» := P2M_GlobalTheory_T_exists_rank_ideal_of_idempotent__3728681f0c39
