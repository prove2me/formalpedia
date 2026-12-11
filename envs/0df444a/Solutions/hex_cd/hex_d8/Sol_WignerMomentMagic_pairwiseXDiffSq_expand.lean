-- Prove2me | solution 1 for WignerMomentMagic.pairwiseXDiffSq_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:53:06.580628+00:00
-- url     : https://prove2.me/submissions/b60a3d32-b93f-4d43-9d7b-c20cd28be881

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (y : Int) (xs : List Int) :
    pairwiseXDiffSq y xs =
      y * y * y * sumPow 1 xs - 2 * (y * y) * sumPow 2 xs + y * sumPow 3 xs := by
  induction xs with
  | nil =>
    simp only [pairwiseXDiffSq, sumPow]; omega
  | cons x xs ih =>
    simp only [pairwiseXDiffSq, sumPow, ipowInt, Int.mul_one]
    rw [ih]
    have hterm : y * x * ((y - x) * (y - x))
        = y * y * y * x - 2 * (y * y) * (x * x) + y * (x * (x * x)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : y * x * (y * y) = y * y * y * x := by
        rw [Int.mul_comm (y * x) (y * y), ← Int.mul_assoc (y * y) y x]
      have a2 : y * x * (y * x) = y * y * (x * x) := by
        rw [Int.mul_assoc y x (y * x), Int.mul_left_comm x y x, ← Int.mul_assoc y y (x * x)]
      have a3 : y * x * (x * y) = y * y * (x * x) := by
        rw [Int.mul_comm x y, Int.mul_assoc y x (y * x), Int.mul_left_comm x y x, ← Int.mul_assoc y y (x * x)]
      have a4 : y * x * (x * x) = y * (x * (x * x)) := Int.mul_assoc _ _ _
      have a5 : 2 * (y * y) * (x * x) = 2 * (y * y * (x * x)) := Int.mul_assoc _ _ _
      rw [a1, a2, a3, a4, a5]
      omega
    rw [hterm, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
