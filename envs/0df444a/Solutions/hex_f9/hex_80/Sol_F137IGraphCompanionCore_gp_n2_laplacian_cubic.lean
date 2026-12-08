-- Prove2me | solution 1 for F137IGraphCompanionCore.gp_n2_laplacian_cubic
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:34.323689+00:00
-- url     : https://prove2.me/submissions/9f8facac-4a08-4438-90cf-ba5b19db3aa1


theorem solution (z : Int) :
    (3 - z) * (5 - z * z) - 1 = z * (z * z) - 3 * (z * z) - 5 * z + 14 := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
