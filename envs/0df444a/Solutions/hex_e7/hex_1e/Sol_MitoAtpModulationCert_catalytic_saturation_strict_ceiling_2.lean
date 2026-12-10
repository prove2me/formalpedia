-- Prove2me | solution 2 for MitoAtpModulationCert.catalytic_saturation_strict_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:02:36.369678+00:00
-- url     : https://prove2.me/submissions/6f8aeb8f-c55b-44a8-b3d2-b68b64ec1c58

theorem solution (A I I_sat : Int)
    (hA : 0 < A) (_hI : 0 <= I) (hSat : 0 < I_sat) :
    A * I < A * (I + I_sat) := by
  exact Int.mul_lt_mul_of_pos_left (by omega) hA
