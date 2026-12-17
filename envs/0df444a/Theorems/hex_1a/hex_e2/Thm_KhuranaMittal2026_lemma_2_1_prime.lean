-- Prove2me | Theorems.hex_1a.hex_e2.Thm_KhuranaMittal2026_lemma_2_1_prime
-- name    : KhuranaMittal2026.lemma_2_1_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:03:50.689467+00:00
-- url     : https://prove2.me/theorems/1ae2a03e-00eb-5b51-909e-140d96267682
-- title:
--   Lemma 2.1: in a union of a chain of UFDs every irreducible element is prime
-- statement:
--   For an increasing chain of subrings of a domain, each a UFD, every irreducible element of the union is prime in the union.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Lemma 2.1

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem lemma_2_1_prime {A : Type*} [CommRing A] [IsDomain A] (R : ℕ → Subring A)
    (hmono : Monotone R) (hufd : ∀ i, UniqueFactorizationMonoid ↥(R i)) (p : ↥(⨆ i, R i))
    (hp : Irreducible p) : Prime p := by
  sorry

end KhuranaMittal2026
