-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_lagrangian_exact_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:08:44.076084+00:00
-- url     : https://prove2.me/submissions/e9558a3e-50d8-4870-a7ab-0aa7fc4d1231

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_66.hex_92.Thm_StabilizerExtentGeometry_pow_succ_mul

open StabilizerExtentGeometry

theorem solution (n : Nat) (hn : 1 ≤ n) :
    G_strange n n * (3 ^ (n / 2) * 2 ^ (n % 2)) = 6 ^ n := by
  unfold G_strange
  have h6 : 6 ^ n = 2 ^ n * 3 ^ n := by
    have : (6 : Nat) = 2 * 3 := rfl
    rw [this, Nat.mul_pow]
  rw [h6]
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
    have h3 : 3 ^ (n / 2) * 3 ^ (n / 2) = 3 ^ n := by
      rw [← Nat.pow_add]
      have : n / 2 + n / 2 = n := by omega
      rw [this]
    rw [Nat.mul_assoc, h3]
  · simp only [hev, ↓reduceIte]
    have hmod1 : n % 2 = 1 := by omega
    rw [hmod1, Nat.pow_one]
    have h2 : 2 ^ (n - 1) * 2 = 2 ^ n := by
      rw [pow_succ_mul 2 n hn, Nat.mul_comm]
    have h3 : 3 ^ (n / 2 + 1) * 3 ^ (n / 2) = 3 ^ n := by
      rw [← Nat.pow_add]
      have : n / 2 + 1 + n / 2 = n := by omega
      rw [this]
    have hre : 2 ^ (n - 1) * 3 ^ (n / 2 + 1) * (3 ^ (n / 2) * 2) =
        (2 ^ (n - 1) * 2) * (3 ^ (n / 2 + 1) * 3 ^ (n / 2)) := by ac_rfl
    rw [hre, h2, h3]
