-- Prove2me | solution 2 for RechtReHigherDegrees.transfer_critical_point_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:31:16.055339+00:00
-- url     : https://prove2.me/submissions/6af9a1f7-9726-45d8-a5bb-b2e34b387886

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n : Int) :
    (n - 1) * (n * (n + 2) - 2 * (3 * n - 2)) + (n - 2) * ((3 * n - 2) - n) = n * (n - 1) * (n - 2) ∧
    (n * (n - 2) + (n * (n + 2) - 2 * (3 * n - 2))) = 2 * (n - 1) * (n - 2) := by
  constructor
  · have h1 : n * (n + 2) - 2 * (3 * n - 2) = n * n - 4 * n + 4 := by
      rw [Int.mul_add, Int.mul_comm n 2]; omega
    have h2 : (3 * n - 2) - n = 2 * (n - 1) := by omega
    rw [h1, h2]
    have h3 : n * n - 4 * n + 4 = (n - 2) * (n - 2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n 2]; omega
    rw [h3]
    have h4 : (n - 1) * ((n - 2) * (n - 2)) + (n - 2) * (2 * (n - 1)) =
        (n - 1) * (n - 2) * ((n - 2) + 2) := by
      rw [Int.mul_add]
      have p1 : (n - 1) * ((n - 2) * (n - 2)) = (n - 1) * (n - 2) * (n - 2) := (Int.mul_assoc _ _ _).symm
      have p2 : (n - 2) * (2 * (n - 1)) = (n - 1) * (n - 2) * 2 := by ac_rfl
      rw [p1, p2]
    have h5 : (n - 2) + 2 = n := by omega
    rw [h4, h5]; ac_rfl
  · have h1 : n * (n - 2) + (n * (n + 2) - 2 * (3 * n - 2)) = 2 * (n * n) - 6 * n + 4 := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_comm n 2]; omega
    have h2 : 2 * (n - 1) * (n - 2) = 2 * (n * n) - 6 * n + 4 := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_one]
      have c1 : 2 * n * n = 2 * (n * n) := Int.mul_assoc 2 n n
      have c2 : 2 * n * 2 = 4 * n := by rw [Int.mul_comm (2 * n) 2, ← Int.mul_assoc]; omega
      omega
    omega
