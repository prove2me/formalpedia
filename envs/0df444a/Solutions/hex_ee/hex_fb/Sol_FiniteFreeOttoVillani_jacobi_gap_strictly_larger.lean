-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_gap_strictly_larger
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:02:25.83095+00:00
-- url     : https://prove2.me/submissions/cc9ad11d-3903-467b-8ba7-12a70fa3fc8b

import Theorems.hex_fc.hex_35.Thm_FiniteFreeOttoVillani_jacobi_spectral_gap_gt_curvature
import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg

open FiniteFreeOttoVillani

theorem solution (d p q : Int) (hd : 2 ≤ d) :
    (p + q) * (p + q) + 2 * (d - 1) < 2 * (2 * d + (p * p - 1) + (q * q - 1)) := by
  have hid := jacobi_spectral_gap_gt_curvature d p q
  have hsq : 0 ≤ (p - q) * (p - q) := sq_nonneg (p - q)
  omega
