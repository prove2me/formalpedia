-- Prove2me | solution 1 for LefebvreLemmas.alg_exponent_two_card_pow_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:40:54.574621+00:00
-- url     : https://prove2.me/submissions/f5f2e0e0-8fc5-42b5-bbda-2cf54a6d45f9

import Mathlib

set_option autoImplicit false
theorem solution {G : Type*} [Group G] [Fintype G] (h : ∀ x : G, x ^ 2 = 1) :
    ∃ n : ℕ, Fintype.card G = 2 ^ n := by
  have hp : IsPGroup 2 G := fun x => ⟨1, by simpa using h x⟩
  simpa only [Nat.card_eq_fintype_card] using hp.exists_card_eq
