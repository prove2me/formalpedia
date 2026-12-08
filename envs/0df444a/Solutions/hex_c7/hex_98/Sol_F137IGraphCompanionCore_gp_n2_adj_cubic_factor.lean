-- Prove2me | solution 1 for F137IGraphCompanionCore.gp_n2_adj_cubic_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:11:55.078865+00:00
-- url     : https://prove2.me/submissions/ef21e2b4-2051-4d39-8894-a9e9011d9359

theorem solution (z : Int) :
    (z + 1) * (z * z - z - 1) = z * (z * z - 2) - 1 := by
  have h1 : (z + 1) * (z * z - z - 1) = z * (z * z - z - 1) + 1 * (z * z - z - 1) :=
    Int.add_mul z 1 (z * z - z - 1)
  have h2 : z * (z * z - z - 1) = z * (z * z) - z * z - z := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
  have h3 : z * (z * z - 2) = z * (z * z) - 2 * z := by
    rw [Int.mul_sub, Int.mul_comm z 2]
  rw [h1, h2, h3, Int.one_mul]
  omega
