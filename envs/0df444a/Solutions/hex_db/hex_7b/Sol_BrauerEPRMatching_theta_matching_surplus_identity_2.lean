-- Prove2me | solution 2 for BrauerEPRMatching.theta_matching_surplus_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:01:37.261233+00:00
-- url     : https://prove2.me/submissions/6dbae657-cca2-4c14-ba8c-3d46486f4cde

theorem solution (d : Int) :
    2 * (d * d + d - 1) - (d + 1) * (2 * d - 1) = d - 1 := by
  have hA : (d + 1) * (2 * d - 1) = d * (2 * d - 1) + (2 * d - 1) := by
    rw [Int.add_mul, Int.one_mul]
  have hB : d * (2 * d - 1) = 2 * (d * d) - d := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_comm d (2 * d), Int.mul_assoc]
  omega
