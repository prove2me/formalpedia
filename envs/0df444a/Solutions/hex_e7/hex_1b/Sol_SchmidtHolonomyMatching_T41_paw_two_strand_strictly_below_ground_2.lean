-- Prove2me | solution 2 for SchmidtHolonomyMatching.T41_paw_two_strand_strictly_below_ground
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:42:01.298312+00:00
-- url     : https://prove2.me/submissions/d4fdc84b-92dd-48a9-8d8b-ba6d17f54f64

theorem solution (d : Int) (hd : 2 ≤ d) :
    (5 - d) * (5 - d) < d * d - 2 * d + 17 := by
  have hid : (d * d - 2 * d + 17) - (5 - d) * (5 - d) = 8 * d - 8 := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  omega
