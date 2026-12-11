-- Prove2me | solution 2 for SLkWildCore.cyclic_shift_parity_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:24:10.624536+00:00
-- url     : https://prove2.me/submissions/ceb4cc83-8a53-433d-8e97-6e737721d6b5

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (k q d : Nat) (hd : d + 1 ≤ k) :
    (2 * q * (k - 1)) % 2 = 0 ∧
    (k * (k - 1)) % 2 = 0 ∧
    ((k - 1 - d) * (k + d)) % 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_assoc, Nat.mul_mod_right]
  · rw [Nat.mul_mod]
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with h0 | h1
    · rw [h0]; simp
    · have hk1 : (k - 1) % 2 = 0 := by omega
      rw [hk1]; simp
  · rw [Nat.mul_mod]
    have ha : (k - 1 - d) % 2 = 0 ∨ (k - 1 - d) % 2 = 1 := by omega
    rcases ha with h0 | h1
    · rw [h0]; simp
    · have hb : (k + d) % 2 = 0 := by omega
      rw [hb]; simp
