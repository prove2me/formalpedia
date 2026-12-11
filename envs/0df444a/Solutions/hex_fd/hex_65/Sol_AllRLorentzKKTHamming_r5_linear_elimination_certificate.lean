-- Prove2me | solution 1 for AllRLorentzKKTHamming.r5_linear_elimination_certificate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:01.995477+00:00
-- url     : https://prove2.me/submissions/f6254a27-ad4a-415d-a841-e9431b6bb2c0

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let phi4_n : Int := 8361; let phi4_d : Int := 10000
    -- c_tz * phi4 = 25/4 * 8361/10000 = 8361/1600; -cS = 1161/800 > 0
    -- lam = (-cS) / (2*(1 - phi4)) = 29025 / 6556
    let lam_n : Int := 29025; let lam_d : Int := 6556
    -- Common denominator 65560000 = 1600 * 40975 = 10000 * 6556:
    let lin_num_sc : Int := 50332 * 10000
    let lin_den_sc : Int := 5239 * 40975 + lam_n * (2 * phi4_d - phi4_n)
    -- 1. cS < 0, lam > 0, and exact linear ceiling < 9111/10000:
    14400 < 2 * 8361 ∧
    lin_num_sc * 10000 < 9111 * lin_den_sc ∧
    -- 2. A_E(9111/10000) = 5*(9111/10000) - 9/2 > 0:
    9 * 10000 < 10 * 9111 ∧
    -- 3. Barycenter coeff A_M(Phi) > 0 at Phi = 9111/10000 (and increasing for Phi >= 9/10):
    --    cM = P*(2P-1)*7 - (8361/1600)*P^2 > 0 AND i1_m = (11639/10000)*P^2 - P > 0 at P = 9111/10000!
    8361 * 9111 < 1600 * 7 * (2 * 9111 - 10000) ∧
    10000 * 10000 < 11639 * 9111 ∧
    0 < lam_n * lam_d := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
