-- Prove2me | solution 1 for LefebvreLemmas.nt_sum_two_coprime_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:31:49.918791+00:00
-- url     : https://prove2.me/submissions/4de3cfbd-8c35-4a3f-8350-9a7e19223ecf

import Mathlib

set_option autoImplicit false

private lemma coprime_add_of_dvd_four (a d : ℕ) (ha : Odd a) (hd : d ∣ 4) :
    Nat.Coprime a (a + d) := by
  rw [Nat.Coprime, add_comm, Nat.gcd_add_self_right]
  have h4 : Nat.Coprime a 4 := by
    have : Nat.Coprime a 2 := Nat.coprime_two_right.2 ha
    simpa using Nat.Coprime.pow_right 2 this
  exact Nat.Coprime.coprime_dvd_right hd h4

theorem solution (n : ℕ) (hn : 6 < n) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a + b = n ∧ Nat.Coprime a b := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨2 * k - 1, 2 * k - 1 + 2, by omega, by omega, by omega, ?_⟩
      exact coprime_add_of_dvd_four _ 2 ⟨k - 1, by omega⟩ (by norm_num)
    · refine ⟨2 * k - 1, 2 * k - 1 + 4, by omega, by omega, by omega, ?_⟩
      exact coprime_add_of_dvd_four _ 4 ⟨k - 1, by omega⟩ (by norm_num)
  · refine ⟨2, 2 * m - 1, by omega, by omega, by omega, ?_⟩
    exact Nat.coprime_two_left.2 ⟨m - 1, by omega⟩
