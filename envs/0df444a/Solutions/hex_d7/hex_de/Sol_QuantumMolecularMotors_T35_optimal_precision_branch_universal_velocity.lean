-- Prove2me | solution 1 for QuantumMolecularMotors.T35_optimal_precision_branch_universal_velocity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:21:25.427998+00:00
-- url     : https://prove2.me/submissions/82541b66-077d-4d40-b4e5-052d231443a8

theorem solution (A d : Int) :
    2 * (A * (A * A + d * d)) = 1 * (A * (A * A) + A * (A * A + d * d) + A * (d * d)) := by
  rw [Int.mul_add A (A * A) (d * d)]
  omega
