-- Prove2me | solution 1 for WignerMomentMagic.T04_deg1_hankel_quadratic_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:51:15.089019+00:00
-- url     : https://prove2.me/submissions/d7b9d53d-7f40-4483-a1db-1a0102de88c9

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (a b : Int) (xs : List Int) :
    sumXPolySq [a, b] xs =
      a * a * sumPow 1 xs + 2 * a * b * sumPow 2 xs + b * b * sumPow 3 xs := by
  induction xs with
  | nil =>
    simp only [sumXPolySq, sumPow]
    omega
  | cons x xs ih =>
    simp only [sumXPolySq, evalPoly, sumPow, ipowInt, Int.mul_zero, Int.add_zero, Int.mul_one]
    rw [ih]
    have hstep : x * ((a + x * b) * (a + x * b))
        = a * a * x + 2 * a * b * (x * x) + b * b * (x * (x * x)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have h1 : x * (a * a) = a * a * x := Int.mul_comm _ _
      have h2 : x * (a * (x * b)) = a * b * (x * x) := by
        rw [Int.mul_left_comm a x b, ← Int.mul_assoc, Int.mul_comm (x * x) (a * b)]
      have h3 : x * (x * b * a) = a * b * (x * x) := by
        rw [Int.mul_comm (x * b) a, Int.mul_left_comm a x b, ← Int.mul_assoc, Int.mul_comm (x * x) (a * b)]
      have h4 : x * (x * b * (x * b)) = b * b * (x * (x * x)) := by
        rw [Int.mul_comm x b, Int.mul_assoc b x (b * x), Int.mul_left_comm x b x,
            ← Int.mul_assoc b b (x * x), Int.mul_comm x (b * b * (x * x)),
            Int.mul_assoc (b * b) (x * x) x, Int.mul_comm (x * x) x]
      have h5 : 2 * a * b * (x * x) = 2 * (a * b * (x * x)) := by
        rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) (x * x)]
      rw [h1, h2, h3, h4, h5]
      omega
    rw [hstep, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
