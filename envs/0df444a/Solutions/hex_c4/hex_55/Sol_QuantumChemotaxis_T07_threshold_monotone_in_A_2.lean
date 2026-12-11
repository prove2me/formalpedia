-- Prove2me | solution 2 for QuantumChemotaxis.T07_threshold_monotone_in_A
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:59:55.3925+00:00
-- url     : https://prove2.me/submissions/cd13b444-601a-4399-a2db-b9c1e8bf4364

theorem solution (A1 A2 : Int) (h : A1 < A2) :
    A1 * (3 * A2 + 2) < A2 * (3 * A1 + 2) := by
  have e1 : A1 * (3 * A2 + 2) = 3 * (A1 * A2) + 2 * A1 := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm A1 3, Int.mul_assoc, Int.mul_comm A1 2]
  have e2 : A2 * (3 * A1 + 2) = 3 * (A1 * A2) + 2 * A2 := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm A2 3, Int.mul_assoc, Int.mul_comm A2 A1,
        Int.mul_comm A2 2]
  rw [e1, e2]
  omega
