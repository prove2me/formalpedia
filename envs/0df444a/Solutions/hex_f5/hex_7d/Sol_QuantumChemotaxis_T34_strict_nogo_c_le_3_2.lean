-- Prove2me | solution 2 for QuantumChemotaxis.T34_strict_nogo_c_le_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:06:18.012037+00:00
-- url     : https://prove2.me/submissions/8186e98a-dbf5-4d8a-a79e-c345c9ec6956

import Theorems.hex_7a.hex_ac.Thm_QuantumChemotaxis_T33_sos_c_le_3_identity
import Theorems.hex_50.hex_43.Thm_QuantumChemotaxis_mul_sq_nonneg

open QuantumChemotaxis

theorem solution (w : Int) (hw : 0 ≤ w) :
    27 * (w * (w + 3)) < 16 * ((1 + w) * ((1 + w) * (1 + w))) := by
  have h := T33_sos_c_le_3_identity w
  have h1 : 0 ≤ 16 * (w * ((2 * w - 1) * (2 * w - 1))) :=
    Int.mul_nonneg (by omega) (mul_sq_nonneg w (2 * w - 1) hw)
  have h2 : 0 ≤ 37 * ((2 * w - 1) * (2 * w - 1)) := mul_sq_nonneg 37 (2 * w - 1) (by omega)
  omega
