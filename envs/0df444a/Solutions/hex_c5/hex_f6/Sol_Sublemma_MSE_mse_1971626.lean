-- Prove2me | solution 1 for Sublemma.MSE.mse_1971626
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:15.202376+00:00
-- url     : https://prove2.me/submissions/a9305a4b-90fc-4aaf-b058-27a456b5a3a6

import Mathlib.Data.Nat.Totient

set_option autoImplicit false

theorem solution : ∀ (n : ℕ), 0 < n →
    (∀ m : ℕ, m.totient = n.totient → m=n) → 4 ∣ n := by
  intro n hn hu
  by_contra h4
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
      · exact absurd ⟨k, by omega⟩ h4
      · exact h
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hmodd
    have ht : m.totient = n.totient := by
      rw [hm, ← two_mul, Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have := hu m ht
    omega
  · have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
    have ht : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have := hu (2 * n) ht
    omega
