-- Prove2me | solution 1 for ExteriorOperatorJensen.two_mul_le_sq_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:05:51.423691+00:00
-- url     : https://prove2.me/submissions/6a358d36-b8b3-4b2f-b144-919cbad11455

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Theorems.hex_c0.hex_33.Thm_ExteriorOperatorJensen_sq_nonneg

open ExteriorOperatorJensen

theorem solution (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h := sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : b * a = a * b := Int.mul_comm b a
    omega
  omega
