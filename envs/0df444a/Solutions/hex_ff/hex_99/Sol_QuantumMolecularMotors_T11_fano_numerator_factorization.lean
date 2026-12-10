-- Prove2me | solution 1 for QuantumMolecularMotors.T11_fano_numerator_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:15:19.341613+00:00
-- url     : https://prove2.me/submissions/1111b3da-7f56-4f46-8a17-acac760fa103

theorem solution (A d : Int) :
    A * A * A + 2 * (A * A) + A * (d * d) - 2 * (d * d)
      = (A * A) * (A + 2) + (A - 2) * (d * d) := by
  rw [Int.mul_add, Int.sub_mul]
  have h1 : A * A * A = A * A * A := rfl
  have h2 : A * A * 2 = 2 * (A * A) := Int.mul_comm (A * A) 2
  omega
