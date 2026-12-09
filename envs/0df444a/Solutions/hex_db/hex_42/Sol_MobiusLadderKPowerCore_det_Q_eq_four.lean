-- Prove2me | solution 1 for MobiusLadderKPowerCore.det_Q_eq_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:27:38.25121+00:00
-- url     : https://prove2.me/submissions/e405aef4-fc3d-435b-bf8b-e904fc9738e1

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_d9.hex_d1.Thm_MobiusLadderKPowerCore_det_Q_combine
import Theorems.hex_bd.hex_6d.Thm_MobiusLadderKPowerCore_pell_equation
import Theorems.hex_ee.hex_d2.Thm_MobiusLadderKPowerCore_pell_step

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (m : Nat) :
    Mat2.det (Mat2.add (Mat2.smul (pell (m + 1)) M6)
                       (Mat2.smul (pellShift (m + 1)) Mat2.id))
    = altSign (m + 1) * 4 := by
  cases m with
  | zero => decide
  | succ k =>
    change (pell (k + 2) * 0 + pell k * 1) * (pell (k + 2) * (-6) + pell k * 1)
           - (pell (k + 2) * 1 + pell k * 0) * (pell (k + 2) * (-1) + pell k * 0)
           = altSign (k + 2) * 4
    have hP2 : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl
    have ⟨_, hPk⟩ := pell_step k
    have hS2 : altSign (k + 2) = altSign k := by
      change -(-(altSign k)) = altSign k
      omega
    have hP3 : pell (k + 2) = 2 * pellLucas k + 3 * pell k := by
      rw [hP2, hPk]; omega
    rw [hP3, hS2]
    exact det_Q_combine (altSign k) (pellLucas k) (pell k) (pell_equation k)
