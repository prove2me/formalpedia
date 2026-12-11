-- Prove2me | solution 2 for QuantumChemotaxis.T36_unified_nogo_c_sat_le_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:06:46.298951+00:00
-- url     : https://prove2.me/submissions/a427b2a6-595e-4f2b-a7c1-2703ba31bcc1

import Theorems.hex_fc.hex_90.Thm_QuantumChemotaxis_T35_sos_detuning_nogo
import Theorems.hex_50.hex_43.Thm_QuantumChemotaxis_mul_sq_nonneg

open QuantumChemotaxis

theorem solution (A d : Int) (hA : 1 ≤ A) :
    (2 ≤ A → 2 * (A * A - d * d) ≤ A * (A * A + d * d)) ∧
    (1 ≤ d * d → 2 * (A * A - d * d) < A * (A * A + d * d)) := by
  constructor
  · intro hA2
    have h1 : A * (A * A + d * d) - 2 * (A * A - d * d) =
              (A - 2) * (A * A) + (A + 2) * (d * d) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul]
      omega
    have p1 : 0 ≤ (A - 2) * (A * A) := mul_sq_nonneg (A - 2) A (by omega)
    have p2 : 0 ≤ (A + 2) * (d * d) := mul_sq_nonneg (A + 2) d (by omega)
    omega
  · intro hd1
    have h1 : A * (A * A + d * d) - 2 * (A * A - d * d) =
              (A * (A * A) - 2 * (A * A) + A + 2) + (A + 2) * (d * d - 1) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.mul_one]
      omega
    have p1 : 0 < A * (A * A) - 2 * (A * A) + A + 2 := (T35_sos_detuning_nogo A (by omega)).2
    have p2 : 0 ≤ (A + 2) * (d * d - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
