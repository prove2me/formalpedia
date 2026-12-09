-- Prove2me | solution 1 for MobiusLadderKPowerCore.u_step_combine
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:25:23.572676+00:00
-- url     : https://prove2.me/submissions/94659e70-abc0-46a0-a485-528b580abb17

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_71.hex_f5.Thm_MobiusLadderKPowerCore_poly_u_step

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (s h p : Int) :
    -6 * (s * (h + 2 * p) * (h + p)) - -s * h * p
    = -s * (3 * h + 4 * p) * (2 * h + 3 * p) := by
  have a1 : s * (h + 2 * p) * (h + p) = s * ((h + 2 * p) * (h + p)) := Int.mul_assoc _ _ _
  have a2 : -6 * (s * ((h + 2 * p) * (h + p))) = -(s * (6 * ((h + 2 * p) * (h + p)))) := by
    rw [Int.neg_mul, Int.mul_left_comm 6 s _]
  have a3 : -s * h * p = -(s * (h * p)) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
  have hPull :
      -6 * (s * (h + 2 * p) * (h + p)) - -s * h * p
      = -(s * (6 * ((h + 2 * p) * (h + p)) - h * p)) := by
    rw [a1, a2, a3, Int.mul_sub]
    omega
  rw [hPull, poly_u_step h p, Int.neg_mul, Int.neg_mul, Int.mul_assoc]
