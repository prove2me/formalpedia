-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm09_cm_pair_hessian_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:34:23.307132+00:00
-- url     : https://prove2.me/submissions/d8b9b1ef-2de3-4b2a-b22b-4b133a0aae0f

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG
import Theorems.hex_9a.hex_5c.Thm_ImmanantHermiteWronskian_int_sq_nonneg

open ImmanantHermiteWronskian

theorem solution (mi mj : Nat) (xi xj : Int) :
    0 ≤ (12 : Int) * (mi : Int) * (mj : Int) * ((xi - xj) * (xi - xj)) := by
  have hsq : 0 ≤ (xi - xj) * (xi - xj) := int_sq_nonneg (xi - xj)
  have hm : 0 ≤ (12 : Int) * (mi : Int) * (mj : Int) := by
    have h1 : (0 : Int) ≤ 12 * (mi : Int) := by omega
    exact Int.mul_nonneg h1 (Int.natCast_nonneg mj)
  exact Int.mul_nonneg hm hsq
