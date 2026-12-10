-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_real_p3_r2_k5_k6_ceilings
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:04:27.760019+00:00
-- url     : https://prove2.me/submissions/5f38004b-16d0-4130-81a6-91d06b0117bd

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    -- beta * (6950/10000) > 5*k/231 + (226/231)*(1 - beta)
    -- Clear denom 231 * 10000^2: B * (6950*231 + 226*10000) > (5*k + 226) * 10000^2
    let lhs_coeff : Int := 6950 * 231 + 226 * 10000
    (5 * 5 + 226 : Int) * 10000 * 10000 < 6494 * lhs_coeff ∧
    (5 * 6 + 226 : Int) * 10000 * 10000 < 6623 * lhs_coeff ∧
    6623 * 3 < 2 * 10000 := by decide
