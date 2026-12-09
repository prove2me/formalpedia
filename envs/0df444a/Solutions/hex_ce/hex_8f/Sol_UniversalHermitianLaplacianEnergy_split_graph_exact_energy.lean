-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.split_graph_exact_energy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:51:43.019252+00:00
-- url     : https://prove2.me/submissions/16d5aaf4-429b-49ee-82f4-476ed0aba0c5

theorem solution (a : Int) :
    27 * (2 * a * (4 * a + 1)) = 3 * (8 * ((3 * a) * (3 * a)) + 6 * (3 * a)) := by
  have h1 : 2 * a * (4 * a + 1) = 8 * (a * a) + 2 * a := by
    rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 a _, ← Int.mul_assoc a 4 a,
        Int.mul_comm a 4, Int.mul_assoc 4 a a]; omega
  have h2 : (3 * a) * (3 * a) = 9 * (a * a) := by
    rw [Int.mul_assoc 3 a _, ← Int.mul_assoc a 3 a, Int.mul_comm a 3, Int.mul_assoc 3 a a]; omega
  omega
