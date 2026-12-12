-- Prove2me | solution 1 for FoldedCubeStarConesSNF.strong_dge4_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:16:48.044799+00:00
-- url     : https://prove2.me/submissions/e2957560-a908-4c75-aa34-5380f90b7c07

import Theorems.hex_66.hex_78.Thm_FoldedCubeStarConesSNF_pow2_gt_twice_add_6

open FoldedCubeStarConesSNF

theorem solution (d : Nat) (hd : 4 ≤ d) :
    2 * ((d + 2) * (d + 2)) < 2 ^ d * (d + 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 4 ≤ k then
      have h1 : 2 * ((k + 2) * (k + 2)) < 2 ^ k * (k + 1) := ih hk
      have hgt : 2 * k + 6 < 2 ^ k := pow2_gt_twice_add_6 k hk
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
      have hrhs : 2 ^ (k + 1) * (k + 1 + 1) = 2 * (2 ^ k * (k + 1)) + 2 * 2 ^ k := by
        have hkb : k + 1 + 1 = (k + 1) + 1 := by omega
        calc 2 ^ (k + 1) * (k + 1 + 1)
            = (2 ^ k * 2) * ((k + 1) + 1) := by rw [Nat.pow_succ 2 k, hkb]
          _ = 2 ^ k * 2 * (k + 1) + 2 ^ k * 2 := by rw [Nat.mul_add (2 ^ k * 2) (k + 1) 1, Nat.mul_one]
          _ = 2 * (2 ^ k * (k + 1)) + 2 * 2 ^ k := by
              rw [Nat.mul_assoc (2 ^ k) 2 (k + 1), Nat.mul_left_comm (2 ^ k) 2 (k + 1), Nat.mul_comm (2 ^ k) 2]
      omega
    else
      have hk3 : k = 3 := by omega
      subst hk3
      decide
