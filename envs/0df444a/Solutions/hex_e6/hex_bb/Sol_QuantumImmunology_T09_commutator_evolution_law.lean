-- Prove2me | solution 1 for QuantumImmunology.T09_commutator_evolution_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:25:48.18546+00:00
-- url     : https://prove2.me/submissions/999bfaf9-c316-470c-a742-d41843ccd6f2

theorem solution (alpha beta dot Lc : Int) :
    alpha * (-(dot * Lc)) + beta * (dot * Lc) = (beta - alpha) * (dot * Lc) := by
  rw [Int.mul_neg, Int.sub_mul]
  omega
