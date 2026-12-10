-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_spectral_gap_gt_curvature
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:02:14.513235+00:00
-- url     : https://prove2.me/submissions/37624179-b104-4a89-9454-d9c147fdae2e

theorem solution (d p q : Int) :
    2 * (2 * d + (p * p - 1) + (q * q - 1)) - ((p + q) * (p + q) + 2 * (d - 1))
      = 2 * (d - 1) + (p - q) * (p - q) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have hc : q * p = p * q := Int.mul_comm q p
  rw [hc]
  omega
