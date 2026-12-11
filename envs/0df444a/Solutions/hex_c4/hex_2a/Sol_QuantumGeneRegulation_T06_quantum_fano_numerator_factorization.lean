-- Prove2me | solution 1 for QuantumGeneRegulation.T06_quantum_fano_numerator_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:04:03.332415+00:00
-- url     : https://prove2.me/submissions/20a21fd4-0b50-4f56-b622-e8305a3726a7

theorem solution (A g d : Int) :
    A * ((A + 2 * g) * (A + 2 * g + 2)) + (A - 2) * (d * d) =
    A * (A * A) + 4 * (A * (A * g)) + 2 * (A * A) + 4 * (A * (g * g)) + 4 * (A * g) +
    A * (d * d) - 2 * (d * d) := by
  have h1 : (A + 2 * g) * (A + 2 * g + 2) =
            A * A + 4 * (A * g) + 2 * A + 4 * (g * g) + 4 * g := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : A * (2 * g) = 2 * (A * g) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
    have e2 : 2 * g * A = 2 * (A * g) := by rw [Int.mul_assoc, Int.mul_comm g A]
    have e3 : 2 * g * (2 * g) = 4 * (g * g) := by
      rw [Int.mul_assoc, ← Int.mul_assoc g 2 g, Int.mul_comm g 2, Int.mul_assoc 2 g g, ← Int.mul_assoc 2 2]
      rfl
    have e4 : A * 2 = 2 * A := Int.mul_comm A 2
    have e5 : 2 * g * 2 = 4 * g := by omega
    rw [e1, e2, e3, e4, e5]
    omega
  rw [h1, Int.sub_mul]
  simp only [Int.mul_add]
  have f1 : A * (4 * (A * g)) = 4 * (A * (A * g)) := by rw [← Int.mul_assoc, Int.mul_comm A 4, Int.mul_assoc]
  have f2 : A * (2 * A) = 2 * (A * A) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
  have f3 : A * (4 * (g * g)) = 4 * (A * (g * g)) := by rw [← Int.mul_assoc, Int.mul_comm A 4, Int.mul_assoc]
  have f4 : A * (4 * g) = 4 * (A * g) := by rw [← Int.mul_assoc, Int.mul_comm A 4, Int.mul_assoc]
  rw [f1, f2, f3, f4]
  omega
