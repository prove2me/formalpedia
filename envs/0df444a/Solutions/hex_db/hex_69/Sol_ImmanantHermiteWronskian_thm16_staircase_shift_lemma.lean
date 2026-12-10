-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm16_staircase_shift_lemma
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:36:14.553497+00:00
-- url     : https://prove2.me/submissions/213505ae-9d93-42e3-8dbb-7f96427dea04

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (i r : Nat) :
    twoStaircaseC1.twoStaircaseC1_shifted i r =
      twoStaircaseC1.twoStaircaseC1_shifted 0 r - (i : Int) * ((r : Int) * ((r : Int) + 1)) := by
  induction r generalizing i with
  | zero =>
    dsimp [twoStaircaseC1.twoStaircaseC1_shifted]
    omega
  | succ k ih =>
    dsimp [twoStaircaseC1.twoStaircaseC1_shifted, twoRowContent]
    rw [ih (i + 1), ih 1]
    have hpoly : ((k : Int) + 1) * ((k : Int) + 1 + 1) =
        (k : Int) * ((k : Int) + 1) + 2 * ((k : Int) + 1) := by
      simp [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have hstep : (i : Int) * (((k : Int) + 1) * ((k : Int) + 1 + 1)) =
        (i : Int) * ((k : Int) * ((k : Int) + 1)) + 2 * ((k : Int) + 1) * (i : Int) := by
      rw [hpoly, Int.mul_add, Int.mul_comm (i : Int) (2 * ((k : Int) + 1))]
    have hcast_i : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    have hi1 : ((i : Int) + 1) * ((k : Int) * ((k : Int) + 1)) =
        (i : Int) * ((k : Int) * ((k : Int) + 1)) + (k : Int) * ((k : Int) + 1) := by
      rw [Int.add_mul, Int.one_mul]
    have h1mul : ((1 : Nat) : Int) * ((k : Int) * ((k : Int) + 1)) = (k : Int) * ((k : Int) + 1) := by
      simp
    rw [hcast_i, h1mul, hi1, hstep]
    omega
