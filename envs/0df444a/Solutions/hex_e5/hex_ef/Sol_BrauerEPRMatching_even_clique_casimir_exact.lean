-- Prove2me | solution 1 for BrauerEPRMatching.even_clique_casimir_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:57:15.781203+00:00
-- url     : https://prove2.me/submissions/73f0505d-c355-4d6a-9963-06e5b6acb103

theorem solution (r d : Int) :
    2 * (r * (2 * r - 1)) + 2 * r * (d - 1) = 2 * (r * (2 * r - 1) + (d - 1) * r) := by
  have h1 : 2 * r * (d - 1) = 2 * ((d - 1) * r) := by
    rw [Int.mul_assoc, Int.mul_comm r (d - 1)]
  rw [Int.mul_add, h1]
