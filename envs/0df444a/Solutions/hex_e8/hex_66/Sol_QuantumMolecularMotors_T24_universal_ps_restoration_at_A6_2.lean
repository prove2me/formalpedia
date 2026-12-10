-- Prove2me | solution 2 for QuantumMolecularMotors.T24_universal_ps_restoration_at_A6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:18:43.561026+00:00
-- url     : https://prove2.me/submissions/8ecb7f83-c8cd-4d81-be5d-f26e90934b7a

import Theorems.hex_9f.hex_2a.Thm_QuantumMolecularMotors_sq_nonneg

open QuantumMolecularMotors

theorem solution (A d : Int) (hA : 6 ≤ A) :
    (A * A) * (6 - A) ≤ (d * d) * (6 + A) := by
  have hL : (A * A) * (6 - A) ≤ 0 := by
    have h1 : 0 ≤ (A * A) * (A - 6) := Int.mul_nonneg (sq_nonneg A) (by omega)
    have h2 : (A * A) * (6 - A) = -((A * A) * (A - 6)) := by
      have : 6 - A = -(A - 6) := by omega
      rw [this, Int.mul_neg]
    omega
  have hR : 0 ≤ (d * d) * (6 + A) := Int.mul_nonneg (sq_nonneg d) (by omega)
  omega
