-- Prove2me | solution 2 for LefebvreLemmas.alg_exponent_two_card_pow_two
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:41:16.756067+00:00
-- url     : https://prove2.me/submissions/fb0e0e56-f781-470c-b6ce-050e33d6bd08

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] [Fintype G] (h : ∀ x : G, x ^ 2 = 1) :
    ∃ n : ℕ, Fintype.card G = 2 ^ n := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Fintype.card_ne_zero ?_⟩
  intro d hd hdvd
  have := Fact.mk hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card d hdvd
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (h g)
  rw [hg] at h2
  exact (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h2
