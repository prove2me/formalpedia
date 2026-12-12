-- Prove2me | solution 2 for FoldedCubeStarConesSNF.strong_core_d_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:16:31.524571+00:00
-- url     : https://prove2.me/submissions/02ccc203-3311-4822-92dc-f6d168e37c58

import Theorems.hex_66.hex_78.Thm_FoldedCubeStarConesSNF_pow2_gt_twice_add_6

open FoldedCubeStarConesSNF

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 2) * (d + 2)) < 2 ^ d * (d + 5) := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk4 : 4 ≤ k then
      have h1 : 2 * ((k + 2) * (k + 2)) < 2 ^ k * (k + 5) := ih (by omega)
      have hgt : 2 * k + 6 < 2 ^ k := pow2_gt_twice_add_6 k hk4
      have h2gt : 2 * (2 * k + 6) < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hgt (by omega)
      have h4k10 : 4 * k + 10 ≤ 2 * 2 ^ k := by
        rw [Nat.mul_add 2 (2 * k) 6, ← Nat.mul_assoc 2 2 k] at h2gt
        omega
      have hsq : 2 * ((k + 1 + 2) * (k + 1 + 2)) = 2 * ((k + 2) * (k + 2)) + 4 * k + 10 := by
        have hka : k + 1 + 2 = (k + 2) + 1 := by omega
        have ha : ((k + 2) + 1) * ((k + 2) + 1) = (k + 2) * (k + 2) + 2 * k + 5 := by
          rw [Nat.add_mul (k + 2) 1, Nat.mul_add (k + 2) (k + 2) 1]; omega
        rw [hka, ha]
        omega
      have hrhs : 2 ^ (k + 1) * (k + 1 + 5) = 2 * (2 ^ k * (k + 5)) + 2 * 2 ^ k := by
        have hkb : k + 1 + 5 = (k + 5) + 1 := by omega
        calc 2 ^ (k + 1) * (k + 1 + 5)
            = (2 ^ k * 2) * ((k + 5) + 1) := by rw [Nat.pow_succ 2 k, hkb]
          _ = 2 ^ k * 2 * (k + 5) + 2 ^ k * 2 := by rw [Nat.mul_add (2 ^ k * 2) (k + 5) 1, Nat.mul_one]
          _ = 2 * (2 ^ k * (k + 5)) + 2 * 2 ^ k := by
              rw [Nat.mul_assoc (2 ^ k) 2 (k + 5), Nat.mul_left_comm (2 ^ k) 2 (k + 5), Nat.mul_comm (2 ^ k) 2]
      omega
    else
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> decide
