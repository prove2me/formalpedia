-- Prove2me | solution 1 for AllRLorentzKKTHamming.r4_complete_rational_certificate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:45:03.372681+00:00
-- url     : https://prove2.me/submissions/507677bc-fb61-47b8-a23e-ca20da9a94c6

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    -- s0 = 13/4 => s0 + 2 = 21/4 => c_tz = (21/4)^2 / 4 = 441/64
    -- p3 = 7273/10000 => c_tz * p3 = (441 * 7273) / 640000 = 3207393 / 640000
    let D0 : Int := 640000
    let ctp : Int := 3207393
    let P : Int := 8361; let Pd : Int := 10000
    -- cS * D0 = (169/16)*D0 - 2*ctp = 169*40000 - 2*3207393 = 345214 > 0
    let cS_sc : Int := 169 * 40000 - 2 * ctp
    -- cE * (D0 * Pd) = 2*P*(-9/4)*D0 - (169/32)*D0*Pd + 2*ctp*P
    let cE_sc : Int := -18 * P * 160000 - 169 * 20000 * Pd + 2 * ctp * P
    -- c1 * (D0 * Pd^2) = P*(26*P - 4*Pd)*(D0/4) - ctp*P^2
    let c1_sc : Int := P * (26 * P - 4 * Pd) * 160000 - ctp * P * P
    -- cM * (D0 * Pd^2) = P*(2*P - Pd)*(30/4)*D0 - ctp*P^2
    let cM_sc : Int := P * (2 * P - Pd) * 30 * 160000 - ctp * P * P
    -- dE * D0 = 2*(-9/4)*D0 + 2*ctp = -2880000 + 6414786 > 0!
    0 < cS_sc ∧ 0 < cM_sc ∧ cE_sc ^ 2 < 4 * cS_sc * c1_sc ∧
    (2880000 : Int) < 2 * ctp ∧
    D0 * Pd < (13 * D0 - 2 * ctp) * P ∧
    2 * ctp * P < (4 * P - Pd) * 30 * 160000 := by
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
