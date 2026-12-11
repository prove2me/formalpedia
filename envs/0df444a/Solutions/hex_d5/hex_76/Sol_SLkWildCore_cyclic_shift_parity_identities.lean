-- Prove2me | solution 1 for SLkWildCore.cyclic_shift_parity_identities
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:21:52.219838+00:00
-- url     : https://prove2.me/submissions/34d29a3f-2883-4ff0-b953-2e89b4471476

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution (k q d : Nat) (hd : d + 1 ≤ k) :
    (2 * q * (k - 1)) % 2 = 0 ∧
    (k * (k - 1)) % 2 = 0 ∧
    ((k - 1 - d) * (k + d)) % 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
  · rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h]; simp
    · have : (k - 1) % 2 = 0 := by omega
      rw [this]; simp
  · rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one (k - 1 - d) with h | h
    · rw [h]; simp
    · have : (k + d) % 2 = 0 := by omega
      rw [this]; simp
