-- Prove2me | solution 2 for F137IGraphCompanionCore.gp_n2_laplacian_cubic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:09:46.659357+00:00
-- url     : https://prove2.me/submissions/15f12fb1-6a05-42d1-a9c5-094af73ed301

theorem solution (z : Int) :
    (3 - z) * (5 - z * z) - 1 = z * (z * z) - 3 * (z * z) - 5 * z + 14 := by
  have h1 : (3 - z) * (5 - z * z) = 3 * (5 - z * z) - z * (5 - z * z) := Int.sub_mul 3 z (5 - z * z)
  have h2 : 3 * (5 - z * z) = 15 - 3 * (z * z) := by rw [Int.mul_sub]; rfl
  have h3 : z * (5 - z * z) = 5 * z - z * (z * z) := by rw [Int.mul_sub, Int.mul_comm z 5]
  rw [h1, h2, h3]
  omega
