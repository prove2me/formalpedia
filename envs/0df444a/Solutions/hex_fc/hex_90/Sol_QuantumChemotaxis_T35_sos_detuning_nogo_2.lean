-- Prove2me | solution 2 for QuantumChemotaxis.T35_sos_detuning_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:06:29.80054+00:00
-- url     : https://prove2.me/submissions/f25eba72-d5ca-4afc-bae0-10e32d938d32

import Theorems.hex_50.hex_43.Thm_QuantumChemotaxis_mul_sq_nonneg

open QuantumChemotaxis

theorem solution (A : Int) (hA : 0 ≤ A) :
    A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 ∧
    0 < A * (A * A) - 2 * (A * A) + A + 2 := by
  have heq : A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 := by
    have sq1 : (A - 1) * (A - 1) = A * A - 2 * A + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [sq1]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    have e2 : A * (2 * A) = 2 * (A * A) := by
      rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
    rw [e2]
  refine ⟨heq, ?_⟩
  have hnn : 0 ≤ A * ((A - 1) * (A - 1)) := mul_sq_nonneg A (A - 1) hA
  omega
