-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.schur_degree_four_global_two_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:07:40.360196+00:00
-- url     : https://prove2.me/submissions/e9cbaa88-616a-42ef-8319-5c21875ee991

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (x y z : Int) :
    4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * (y - z) ^ 2 * (x - y - z) ^ 2 ∧
    0 ≤ x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y) := by
  have hid : 4 * (x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - z) * (y - x) + z ^ 2 * (z - x) * (z - y))
      = (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z) ^ 2
        + 3 * (y - z) ^ 2 * (x - y - z) ^ 2 := by grind
  have h1 := sq_nonneg_int (2 * x ^ 2 - y ^ 2 - z ^ 2 - x * y - x * z + 2 * y * z)
  have h2 := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (sq_nonneg_int (y - z)))
      (sq_nonneg_int (x - y - z))
  exact ⟨hid, by omega⟩
