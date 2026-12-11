-- Prove2me | solution 1 for Airr_911T00.hyp_path_n4_th2_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:48:27.755261+00:00
-- url     : https://prove2.me/submissions/65a898e1-ddff-495e-b334-180347db3bda

import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 2 ≤ d) :
    2 * (d * d + 5 * d + 5) < 2 ^ (d + 1) * (d + 3) := by
  by_cases hd2 : d = 2
  · subst hd2; decide
  · by_cases hd3 : d = 3
    · subst hd3; decide
    · by_cases hd4 : d = 4
      · subst hd4; decide
      · have hd5 : 5 ≤ d := by omega
        have hpow : 4 * d ≤ 2 ^ d := pow2_ge_4d d (by omega)
        have hpow1 : 8 * d ≤ 2 ^ (d + 1) := by
          have hp : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
          omega
        have hdd : d * (d + 3) = d * d + 3 * d := by rw [Nat.mul_add, Nat.mul_comm d 3]
        have hlin1 : 2 * (d * d + 5 * d + 5) ≤ 2 * (d * (d + 3)) + 6 * d := by rw [hdd]; omega
        have hstrict : 6 * d < (6 * d) * (d + 3) := by
          have hs1 : (6 * d) * 2 ≤ (6 * d) * (d + 3) := Nat.mul_le_mul_left (6 * d) (by omega)
          have hd_pos : 1 ≤ d := by omega
          omega
        have heq : 2 * (d * (d + 3)) = (2 * d) * (d + 3) := (Nat.mul_assoc 2 d (d + 3)).symm
        have hsum : (2 * d) * (d + 3) + (6 * d) * (d + 3) = (8 * d) * (d + 3) := by
          rw [← Nat.add_mul]
          have : 2 * d + 6 * d = 8 * d := by omega
          rw [this]
        have hpow2 : (8 * d) * (d + 3) ≤ 2 ^ (d + 1) * (d + 3) := Nat.mul_le_mul_right (d + 3) hpow1
        omega
