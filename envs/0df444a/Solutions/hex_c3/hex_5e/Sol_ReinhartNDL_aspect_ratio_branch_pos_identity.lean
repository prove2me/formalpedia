-- Prove2me | solution 1 for ReinhartNDL.aspect_ratio_branch_pos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:38:17.755513+00:00
-- url     : https://prove2.me/submissions/9d952893-7e6a-4a61-8ad8-d44dcc381b40

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK
import Theorems.hex_7f.hex_fa.Thm_ReinhartNDL_sq_add
import Theorems.hex_13.hex_e6.Thm_ReinhartNDL_sq_sub

open ReinhartNDL

theorem solution (D x z : Int) :
    ((D + 1) * ((x + z) * (x + z)) - 2 * (x * x + z * z)) - 4 * D * x * z
      = (D - 1) * ((x - z) * (x - z)) := by
  rw [sq_add x z, sq_sub x z]
  rw [Int.add_mul D 1, Int.sub_mul D 1, Int.one_mul, Int.one_mul]
  rw [Int.mul_add D, Int.mul_add D, Int.mul_add D, Int.mul_sub D]
  have h1 : D * (2 * (x * z)) = 2 * (D * (x * z)) := by
    rw [← Int.mul_assoc D 2 (x * z), Int.mul_comm D 2, Int.mul_assoc 2 D (x * z)]
  have h2 : 4 * D * x * z = 4 * (D * (x * z)) := by
    rw [Int.mul_assoc (4 * D) x z, Int.mul_assoc 4 D (x * z)]
  rw [h1, h2]
  omega
