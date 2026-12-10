-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_quaternionic_p3_r2_k3_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:04:44.315185+00:00
-- url     : https://prove2.me/submissions/6968d0e5-09dc-4098-9a33-02f0ff69845f

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    let z0 : Int := 768; let z1 : Int := 769; let M : Int := 1000
    12 * z0 * z0 * M + 2 * z0 * z0 * z0 < 8 * M * M * M ∧
    8 * M * M * M < 12 * z1 * z1 * M + 2 * z1 * z1 * z1 ∧
    let fz0_num : Int := 8 * M * M * M * z0 + 18 * M * M * z0 * z0 + 12 * M * z0 * z0 * z0 + z0 * z0 * z0 * z0
    let df_step : Int := -8 * M * M * M + 12 * M * z0 * z0 + 2 * z0 * z0 * z0
    109207 * 35 * z0 * z0 * 10 < fz0_num + df_step ∧
    (4 * 3 + 31 : Int) * 100000 * 10000 < 6212 * (109207 * 35 + 31 * 100000) ∧
    6212 * 25 < 16 * 10000 := by decide
