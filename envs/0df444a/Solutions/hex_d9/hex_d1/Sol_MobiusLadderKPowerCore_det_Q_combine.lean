-- Prove2me | solution 1 for MobiusLadderKPowerCore.det_Q_combine
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:27:21.341763+00:00
-- url     : https://prove2.me/submissions/ccd110e3-23e0-47c3-aba2-c7f64f6513f4

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_3a.hex_6b.Thm_MobiusLadderKPowerCore_poly_det_Q

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (s h p : Int) (hPell : h * h - 2 * p * p = s) :
    ((2 * h + 3 * p) * 0 + p * 1) * ((2 * h + 3 * p) * (-6) + p * 1)
      - ((2 * h + 3 * p) * 1 + p * 0) * ((2 * h + 3 * p) * (-1) + p * 0)
    = s * 4 := by
  have s1 : (2 * h + 3 * p) * 0 + p * 1 = p := by omega
  have s2 : (2 * h + 3 * p) * (-6) + p * 1 = -6 * (2 * h + 3 * p) + p := by omega
  have s3 : (2 * h + 3 * p) * 1 + p * 0 = 2 * h + 3 * p := by omega
  have s4 : (2 * h + 3 * p) * (-1) + p * 0 = -(2 * h + 3 * p) := by omega
  rw [s1, s2, s3, s4, Int.mul_neg]
  have hSub : p * (-6 * (2 * h + 3 * p) + p) - -((2 * h + 3 * p) * (2 * h + 3 * p))
              = p * (-6 * (2 * h + 3 * p) + p) + (2 * h + 3 * p) * (2 * h + 3 * p) := by omega
  rw [hSub, poly_det_Q h p, hPell]
  exact Int.mul_comm 4 s
