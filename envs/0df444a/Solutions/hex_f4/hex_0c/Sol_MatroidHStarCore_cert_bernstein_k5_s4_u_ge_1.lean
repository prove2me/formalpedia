-- Prove2me | solution 1 for MatroidHStarCore.cert_bernstein_k5_s4_u_ge_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:39:30.541243+00:00
-- url     : https://prove2.me/submissions/11dbbe2c-7a80-426a-b80c-8eef4ce0543d

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 10 poly_k5_s4_u_ge_1 x (x + y) := by
  have h : evalHomog 10 poly_k5_s4_u_ge_1 x (x + y) = (630000:Int) * x^0 * y^10 + (6300000:Int) * x^1 * y^9 + (27090000:Int) * x^2 * y^8 + (65520000:Int) * x^3 * y^7 + (98039340:Int) * x^4 * y^6 + (92533140:Int) * x^5 * y^5 + (52514280:Int) * x^6 * y^4 + (15752520:Int) * x^7 * y^3 + (2133180:Int) * x^8 * y^2 + (316260:Int) * x^9 * y^1 + (15120:Int) * x^10 * y^0 := by
    simp [evalHomog, poly_k5_s4_u_ge_1, List.range_succ, List.getD]
    ring
  rw [h]
  positivity
