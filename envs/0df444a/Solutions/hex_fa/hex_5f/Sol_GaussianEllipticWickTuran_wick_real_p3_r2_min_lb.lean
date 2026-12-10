-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_real_p3_r2_min_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:04:16.23952+00:00
-- url     : https://prove2.me/submissions/07e01157-ed79-4eae-a88a-025ad55e9146

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    let z0 : Int := 278; let z1 : Int := 279; let M : Int := 1000
    -- f'(z) = (-10/z^2 + 120 + 32z)/231
    120 * z0 * z0 * M + 32 * z0 * z0 * z0 < 10 * M * M * M ∧
    10 * M * M * M < 120 * z1 * z1 * M + 32 * z1 * z1 * z1 ∧
    let fz0_num : Int := 10 * M * M * M * z0 + 90 * M * M * z0 * z0 + 120 * M * z0 * z0 * z0 + 16 * z0 * z0 * z0 * z0
    let df_step : Int := -10 * M * M * M + 120 * M * z0 * z0 + 32 * z0 * z0 * z0
    6950 * 231 * z0 * z0 * M < (fz0_num + df_step) * 10 := by decide
