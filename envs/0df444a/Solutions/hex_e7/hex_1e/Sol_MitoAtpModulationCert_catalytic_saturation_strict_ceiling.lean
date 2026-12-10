-- Prove2me | solution 1 for MitoAtpModulationCert.catalytic_saturation_strict_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:02:06.745257+00:00
-- url     : https://prove2.me/submissions/1cbf960c-2c57-4053-b99f-096dda0c7319

import Mathlib
theorem solution (A I I_sat : Int)
    (hA : 0 < A) (_hI : 0 <= I) (hSat : 0 < I_sat) :
    A * I < A * (I + I_sat) := by
  nlinarith [mul_pos hA hSat]
