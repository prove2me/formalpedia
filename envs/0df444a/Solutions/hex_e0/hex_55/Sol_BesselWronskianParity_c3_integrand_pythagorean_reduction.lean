-- Prove2me | solution 1 for BesselWronskianParity.c3_integrand_pythagorean_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:01:07.200884+00:00
-- url     : https://prove2.me/submissions/8c4cbf9c-5ddd-405c-a23c-6aeb978ec435

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution
    (y z fy fz fpy fpz i2y i2z : Int)
    (hy : 2 * (y * fpy - fy) = y * i2y)
    (hz : 2 * (z * fpz - fz) = z * i2z) :
    2 * (y * z * z * fpy * fz + z * y * y * fpz * fy - (y * y + z * z) * fy * fz)
    = y * z * (z * i2y * fz + y * i2z * fy) := by
  grind
