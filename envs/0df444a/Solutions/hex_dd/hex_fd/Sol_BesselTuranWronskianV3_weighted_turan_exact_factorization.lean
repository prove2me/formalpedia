-- Prove2me | solution 1 for BesselTuranWronskianV3.weighted_turan_exact_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:13:25.117829+00:00
-- url     : https://prove2.me/submissions/94e4ceed-f4b6-4d2f-af56-4ce401a70380

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (mN mD uN uD xN xD : Int) :
    let m2 := mN * mN
    let md2 := mD * mD
    let u2 := uN * uN
    let ud2 := uD * uD
    let x2 := xN * xN
    -- Cleared terms with common denominator (mD^2 * uN^2 * uD^2 * xN^2):
    -- Wait: clear m^2/u^2 -> mN^2 * uD^4 * xN^2 (scaled by uD^2 * uN^2 * xN^2 * mD^2)
    -- Use homogeneous cleared variables: U = uN * xN * mD, V = uD * xN * mD, C = uN * uD * xD * mD
    -- Better: express directly in cleared (a, b, r) with m = mN/mD, u = uN/uD, c = xD/xN:
    -- Multiply entire identity by (mD^4 * uN^2 * uD^2 * xN^2):
    let term1 := m2 * md2 * (ud2 * ud2) * x2
    let term2 := (m2 - md2) * u2 * (uN * mD * xN + 2 * mN * uD * xD) * (uN * mD * xN + 2 * mN * uD * xD)
    let term3 := mN * (mN + 2 * mD) * ud2 * (uD * mD * xN - 2 * (mN + mD) * uN * xD) *
                   (uD * mD * xN - 2 * (mN + mD) * uN * xD)
    let term4 := (mN + mD) * (mN + mD) * md2 * (u2 * u2) * x2
    let deltaCleared := term1 - term2 + term3 - term4
    let Sminus3c := (u2 + ud2) * xN - 3 * uN * uD * xD
    let Pminus2m1c := (ud2 - u2) * xN * mD - (2 * mN + mD) * uN * uD * xD
    let rhsCleared := 2 * mN * (mN + mD) * mD *
        (Sminus3c * Pminus2m1c + (2 * mN + mD) * (uN * uD * xD) * (uN * uD * xD))
    deltaCleared = rhsCleared := by
  grind
