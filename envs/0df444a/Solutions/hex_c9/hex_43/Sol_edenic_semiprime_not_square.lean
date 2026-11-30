-- Prove2me | solution 1 for edenic_semiprime_not_square
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-25T07:29:08.399982+00:00
-- url     : https://prove2.me/submissions/54815a82-fc27-4236-abb6-d184bdcf5901

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Theorems.hex_bf.hex_fb.Thm_edenic_semiprime_mod_four

theorem solution (n : ℕ) (h : IsEdenicSemiprime n) :
    ¬∃ k, k ^ 2 = n := by
  have h4 : n % 4 = 3 := edenic_semiprime_mod_four n h
  rintro ⟨k, hk⟩
  have hsq : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have trich : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases trich with h | h | h | h <;> rw [h] <;> decide
  rcases hsq with h0 | h1
  · rw [hk] at h0
    omega
  · rw [hk] at h1
    omega
