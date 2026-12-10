-- Prove2me | solution 1 for QuantumMolecularMotors.T01_enaqt_amgm_exact_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:13:00.129873+00:00
-- url     : https://prove2.me/submissions/9b59ffbe-c95f-486f-b0dd-ada23f71230e

import Theorems.hex_27.hex_80.Thm_QuantumMolecularMotors_mul_sub_sq

open QuantumMolecularMotors

theorem solution (A d : Int) :
    A * A + d * d - 2 * A * d = (A - d) * (A - d) := by
  rw [mul_sub_sq A d]; omega
