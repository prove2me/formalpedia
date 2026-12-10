-- Prove2me | solution 1 for GaussianEllipticWickTuran.motzkin_straus_factor_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:00:04.272273+00:00
-- url     : https://prove2.me/submissions/d59e4bbe-bbdd-4ba8-8812-b59b1da02ea7

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (r : Int) :
    r * (r - 1) = (r - 1) * r := Int.mul_comm r (r - 1)
