-- Prove2me | Theorems.hex_41.hex_24.Thm_GlobalTheory_etale_prime_le_map_of_unique
-- name    : GlobalTheory.etale_prime_le_map_of_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:03.66603+00:00
-- url     : https://prove2.me/theorems/412445ef-d80f-5f57-91f8-09fd3a16aadf
-- title:
--   Global Theory: etale prime le map of unique
-- statement:
--   The Global Theory construction uses the etale prime le map of unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleUniquePrimeLeMapMaximal.lean#L5-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleUniquePrimeLeMapMaximal.lean#L5-L38

import Mathlib
import Definitions.hex_ea.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleUniquePrimeLeMapMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.etale_prime_le_map_of_unique (B A : Type) [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.Etale B A] (P : Ideal B) (hP : P.IsMaximal) (Q : Ideal A)
    (hQ : ∀ Q' : Ideal A, Q'.IsPrime → P.map (algebraMap B A) ≤ Q' → Q' = Q) :
    Q ≤ P.map (algebraMap B A) := by sorry
