-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm18_n4_residual_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:15:50.515268+00:00
-- url     : https://prove2.me/submissions/5ab3eb79-19fa-436d-ba76-40d752687aa3


theorem solution (x1 x2 y1 y2 : Int)
    (hy1 : 0 ≤ y1)
    (hKu : 0 ≤ 9 * x2 - 8 * x1)
    (hda : 0 ≤ 4 * x1 - 3 * x2) (hdb : 0 ≤ 4 * y1 - 3 * y2) :
    0 ≤ 24 * (36 * (x2 * y2) - 32 * (x1 * y2) - 32 * (x2 * y1) + 32 * (x1 * y1))
        - (36 * x2 - 32 * x1) * (36 * y2 - 32 * y1) := by
  have := Int.mul_nonneg hKu hdb
  have := Int.mul_nonneg hda hdb
  have := Int.mul_nonneg hKu hy1
  have := Int.mul_nonneg hda hy1
  have := Int.mul_nonneg hKu hda
  have := Int.mul_nonneg hdb hy1
  have := Int.mul_nonneg hKu hKu
  have := Int.mul_nonneg hda hda
  have := Int.mul_nonneg hdb hdb
  have := Int.mul_nonneg hy1 hy1
  grind
