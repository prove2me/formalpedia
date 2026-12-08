-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm5_block_coprimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:49:08.035021+00:00
-- url     : https://prove2.me/submissions/c8df8908-c9a2-4f09-a461-af0479964912

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution (h c : Nat) :
    Nat.gcd (2 * h + 1) (h * (h + 1)) = 1 ∧ Nat.gcd (c + 1) c = 1 := by
  constructor
  · have hmul : 4 * (h * (h + 1)) + 1 = (2 * h + 1) * (2 * h + 1) := by
      have h1 : (2 * h + 1) * (2 * h + 1) = 4 * (h * h) + 4 * h + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : 2 * h * (2 * h) = 4 * (h * h) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
        omega
      rw [h1, Nat.mul_add, Nat.mul_one, Nat.mul_add]
    have hd1 : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣ (2 * h + 1) * (2 * h + 1) :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
    have hd2 : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣ 4 * (h * (h + 1)) :=
      Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _)
    rw [← hmul] at hd1
    have hd3 : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣ 1 :=
      (Nat.dvd_add_right hd2).mp hd1
    exact Nat.dvd_one.mp hd3
  · have hd1 : Nat.gcd (c + 1) c ∣ c + 1 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (c + 1) c ∣ c := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (c + 1) c ∣ 1 := (Nat.dvd_add_right hd2).mp hd1
    exact Nat.dvd_one.mp hd3
