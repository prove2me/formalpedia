-- Prove2me | solution 1 for MobiusLadderKPowerCore.poly_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:25:57.345651+00:00
-- url     : https://prove2.me/submissions/f3a4a88a-33ce-4c20-8cf1-85a31de8573d

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (h p : Int) :
    (h + 2 * p) * (h + p) - (3 * h + 4 * p) * p = h * h - 2 * p * p := by
  have c1 : (2 * p) * h = 2 * (h * p) := by rw [Int.mul_assoc, Int.mul_comm p h]
  have c2 : (2 * p) * p = 2 * (p * p) := Int.mul_assoc _ _ _
  have c3 : (3 * h) * p = 3 * (h * p) := Int.mul_assoc _ _ _
  have c4 : (4 * p) * p = 4 * (p * p) := Int.mul_assoc _ _ _
  have c5 : 2 * p * p = 2 * (p * p) := Int.mul_assoc _ _ _
  rw [c5]
  simp only [Int.add_mul, Int.mul_add, c1, c2, c3, c4]
  omega
