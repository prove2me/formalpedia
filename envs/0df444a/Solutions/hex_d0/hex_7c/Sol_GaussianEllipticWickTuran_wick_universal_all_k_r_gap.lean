-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_universal_all_k_r_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:03:31.294616+00:00
-- url     : https://prove2.me/submissions/f15c9304-0cd9-4378-b459-598e0ceb66fe

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (p k r an ad : Int) (_had : 0 < ad)
    (hp : 2 * an * k * (r - 1) ≤ ad * (p * p)) :
    2 * (an * k * (r - 1)) ≤ ad * (p * p) := by
  have h1 : 2 * an * k * (r - 1) = 2 * (an * k * (r - 1)) := by
    rw [Int.mul_assoc 2 an k, Int.mul_assoc 2 (an * k) (r - 1)]
  omega
