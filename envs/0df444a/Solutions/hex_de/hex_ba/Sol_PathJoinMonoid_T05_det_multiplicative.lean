-- Prove2me | solution 1 for PathJoinMonoid.T05_det_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:29:22.807404+00:00
-- url     : https://prove2.me/submissions/9bcaf8a6-7641-451e-81f1-1ca40b9562af

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (x y : Mat2) : det (mul x y) = det x * det y := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨a1, b1, c1, d1⟩
  simp only [det, mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : a * a1 * (c * b1) = a * b1 * (c * a1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm a1 c b1, Int.mul_comm a1 b1,
        Int.mul_left_comm b1 c a1]
  have h2 : b * c1 * (d * d1) = b * d1 * (d * c1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm c1 d d1, Int.mul_comm c1 d1,
        Int.mul_left_comm d1 d c1]
  have h3 : a * a1 * (d * d1) = a * d * (a1 * d1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm a1 d d1]
  have h4 : b * c1 * (c * b1) = b * c * (b1 * c1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm c1 c b1, Int.mul_comm c1 b1]
  have h5 : a * b1 * (d * c1) = a * d * (b1 * c1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b1 d c1]
  have h6 : b * d1 * (c * a1) = b * c * (a1 * d1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm d1 c a1, Int.mul_comm d1 a1]
  omega
