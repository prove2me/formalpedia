-- Prove2me | solution 2 for GlobalTheory.CovTop.Sizes.coprime_fifteen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:57:28.118487+00:00
-- url     : https://prove2.me/submissions/3190155d-cfd9-4282-94f8-c432fbf477e6

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution {g : ℕ} (hg : g.Prime) (h : 15 < g) : Nat.Coprime 15 g := by
  have h3 : ¬ 3 ∣ g := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hg).1 d; omega
  have h5 : ¬ 5 ∣ g := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hg).1 d; omega
  have : Nat.Coprime 3 g := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have h' : Nat.Coprime 5 g := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5
  exact (show (15:ℕ) = 3*5 by norm_num) ▸ Nat.Coprime.mul this h'
