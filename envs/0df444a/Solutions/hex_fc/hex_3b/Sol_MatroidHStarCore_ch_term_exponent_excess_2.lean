-- Prove2me | solution 2 for MatroidHStarCore.ch_term_exponent_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:40:39.378405+00:00
-- url     : https://prove2.me/submissions/32212b0e-8825-4a49-a21d-9061bbbb9d5e

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (k j : Nat) (hk : 2 ≤ k) :
    k * (j + 1) = (k - 1 + j) + (k - 1) * j + 1 ∧ (k - 1 + j) < k * (j + 1) := by
  have h1 : k * (j + 1) = (k - 1 + j) + (k - 1) * j + 1 := by
    have hk' : k = (k - 1) + 1 := by omega
    calc k * (j + 1) = ((k - 1) + 1) * (j + 1) := by rw [← hk']
    _ = (k - 1) * (j + 1) + (j + 1) := by rw [Nat.add_mul, Nat.one_mul]
    _ = (k - 1) * j + (k - 1) + (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = (k - 1 + j) + (k - 1) * j + 1 := by omega
  exact ⟨h1, by omega⟩
