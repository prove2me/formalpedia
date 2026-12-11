-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm18_n4_residual_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:18:17.719176+00:00
-- url     : https://prove2.me/submissions/20336bcc-2849-4aa3-be07-9e8cb183a4c4

import Theorems.hex_06.hex_1b.Thm_UnitaryMultFiniteFree_int_mul_nonneg
import Theorems.hex_41.hex_3e.Thm_UnitaryMultFiniteFree_mul_four_rearrange

open UnitaryMultFiniteFree

theorem solution (x1 x2 y1 y2 : Int)
    (hy1 : 0 ≤ y1)
    (hKu : 0 ≤ 9 * x2 - 8 * x1)
    (hda : 0 ≤ 4 * x1 - 3 * x2) (hdb : 0 ≤ 4 * y1 - 3 * y2) :
    0 ≤ 24 * (36 * (x2 * y2) - 32 * (x1 * y2) - 32 * (x2 * y1) + 32 * (x1 * y1))
        - (36 * x2 - 32 * x1) * (36 * y2 - 32 * y1) := by
  have hId :
      24 * (36 * (x2 * y2) - 32 * (x1 * y2) - 32 * (x2 * y1) + 32 * (x1 * y1))
        - (36 * x2 - 32 * x1) * (36 * y2 - 32 * y1)
      = 16 * ((9 * x2 - 8 * x1) * (4 * y1 - 3 * y2))
        + 64 * (y1 * (4 * x1 - 3 * x2)) := by
    have e1 : (36 * x2 - 32 * x1) * (36 * y2 - 32 * y1)
        = 1296 * (x2 * y2) - 1152 * (x2 * y1) - 1152 * (x1 * y2) + 1024 * (x1 * y1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
          mul_four_rearrange 36 x2 36 y2,
          mul_four_rearrange 36 x2 32 y1,
          mul_four_rearrange 32 x1 36 y2,
          mul_four_rearrange 32 x1 32 y1]
      omega
    have e2 : (9 * x2 - 8 * x1) * (4 * y1 - 3 * y2)
        = 36 * (x2 * y1) - 27 * (x2 * y2) - 32 * (x1 * y1) + 24 * (x1 * y2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
          mul_four_rearrange 9 x2 4 y1,
          mul_four_rearrange 9 x2 3 y2,
          mul_four_rearrange 8 x1 4 y1,
          mul_four_rearrange 8 x1 3 y2]
      omega
    have e3 : y1 * (4 * x1 - 3 * x2) = 4 * (x1 * y1) - 3 * (x2 * y1) := by
      rw [Int.mul_sub, Int.mul_comm y1 (4 * x1), Int.mul_assoc,
          Int.mul_comm y1 (3 * x2), Int.mul_assoc]
    rw [e1, e2, e3]
    omega
  rw [hId]
  exact Int.add_nonneg
    (int_mul_nonneg (by omega) (int_mul_nonneg hKu hdb))
    (int_mul_nonneg (by omega) (int_mul_nonneg hy1 hda))
