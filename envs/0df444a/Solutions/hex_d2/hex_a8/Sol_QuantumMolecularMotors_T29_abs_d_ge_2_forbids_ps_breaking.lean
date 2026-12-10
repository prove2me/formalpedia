-- Prove2me | solution 1 for QuantumMolecularMotors.T29_abs_d_ge_2_forbids_ps_breaking
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:20:01.349803+00:00
-- url     : https://prove2.me/submissions/dc983055-c07f-406d-91d9-c0dff3ccd094

import Theorems.hex_1d.hex_e7.Thm_QuantumMolecularMotors_T26_ps_window_strictly_below_four

open QuantumMolecularMotors

theorem solution (A d : Int) (hA : 0 ≤ A) (hd : 4 ≤ d * d) :
    (A * A) * (6 - A) < (d * d) * (6 + A) := by
  have h1 : (A * A) * (6 - A) < 4 * (6 + A) := T26_ps_window_strictly_below_four A hA
  have h2 : 4 * (6 + A) ≤ (d * d) * (6 + A) := Int.mul_le_mul_of_nonneg_right hd (by omega)
  omega
