-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_complex_p3_r2_min_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:03:43.080241+00:00
-- url     : https://prove2.me/submissions/dd86e80d-8f90-41f0-b324-7cee2a207fb2

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    -- f'(z) = (-2/z^2 + 9 + 2z) / 20: check -2/z0^2 + 9 + 2*z0 < 0 at z0 = 449/1000 and > 0 at z1 = 450/1000
    -- At z0 = 449/1000: 9*449^2*1000 + 2*449^3 < 2*1000^3
    9 * (449 : Int) ^ 2 * 1000 + 2 * 449 ^ 3 < 2 * 1000 ^ 3 ∧
    -- At z1 = 450/1000: 2*1000^3 < 9*450^2*1000 + 2*450^3
    2 * (1000 : Int) ^ 3 < 9 * 450 ^ 2 * 1000 + 2 * 450 ^ 3 ∧
    -- Tangent lower bound: since f'(z1) > 0 and z* in (z0, z1), f(z*) >= f(z0) + f'(z0)*(z1 - z0)!
    -- Actually even simpler: since f is convex and f'(z0) < 0 < f'(z1),
    -- f(z) >= f(z0) + f'(z0)*(z1 - z0) for ALL z > 0 (since at z <= z0, f(z) >= f(z0); at z >= z1, f(z) >= f(z1) >= f(z0)+f'(z0)*(z1-z0))!
    -- Verify f(449/1000) + f'(449/1000)*(1/1000) > 8848/10000:
    -- f(z0) = (2*1000/449 + 9 + 9*449/1000 + 449^2/1000^2)/20
    -- f'(z0)*(1/1000) = (-2*1000/449^2 + 9/1000 + 2*449/1000^2)/20
    -- Clear denom 20 * 449^2 * 1000^2:
    let z0 : Int := 449; let M : Int := 1000
    let fz0_num : Int := 2 * M * M * M * z0 + 9 * M * M * z0 * z0 + 9 * M * z0 * z0 * z0 + z0 * z0 * z0 * z0
    let df_step : Int := -2 * M * M * M + 9 * M * z0 * z0 + 2 * z0 * z0 * z0
    8848 * 20 * z0 * z0 * M < (fz0_num + df_step) * 10 := by decide
