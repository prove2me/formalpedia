-- Prove2me | solution 1 for RectangularKroneckerSharp.mul_scalar_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:57:24.652762+00:00
-- url     : https://prove2.me/submissions/2919332c-f9fe-47b0-a60a-219fb39e7db5

theorem solution (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by
  rw [Int.mul_assoc k1 x (k2 * y), ← Int.mul_assoc x k2 y, Int.mul_comm x k2,
      Int.mul_assoc k2 x y, ← Int.mul_assoc k1 k2 (x * y)]
