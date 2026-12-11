-- Prove2me | solution 1 for GlobalTheory.KZ.ES.DescInv.exists_dvd_pow_mul_coprime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:49:33.897533+00:00
-- url     : https://prove2.me/submissions/921aa4a5-69cd-4009-b14e-9d823c9f14b9

import Mathlib

theorem solution (M : ℕ) (hM : 0 < M) :
    ∀ N : ℕ, 0 < N → ∃ e b : ℕ, 0 < b ∧ Nat.Coprime M b ∧ N ∣ M ^ e * b := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases hg : Nat.gcd M N = 1
    · exact ⟨0, N, hN, hg, by simp⟩
    · have gpos : 0 < Nat.gcd M N := Nat.gcd_pos_of_pos_left _ hM
      have g1 : 1 < Nat.gcd M N := by omega
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_right M N
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; omega
        · exact h
      have hlt : k < N := by
        rw [hk]; nlinarith
      obtain ⟨e, b, hb, hc, hd⟩ := ih k hlt hkpos
      refine ⟨e + 1, b, hb, hc, ?_⟩
      rw [hk, pow_succ]
      have : Nat.gcd M N ∣ M := Nat.gcd_dvd_left M N
      have h2 : Nat.gcd M N * k ∣ M * (M ^ e * b) := Nat.mul_dvd_mul this hd
      calc Nat.gcd M N * k ∣ M * (M ^ e * b) := h2
        _ = M ^ e * M * b := by ring
