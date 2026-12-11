-- Prove2me | solution 1 for NonAbelianADERicciChasms.ade_e7_2O_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:48:20.798841+00:00
-- url     : https://prove2.me/submissions/6b004874-011e-40ec-a3dd-d67a761031aa

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution :
    (3 * 1 - (-1) * (-1) = 2)
    ∧ (3 + 1 = 4)
    ∧ ((3 : Int) * 3 > 4 * 2)
    ∧ ((1 - (-1)) * ((1 - (-1)) * (0 - (-1)) - 1 * 1)
       - 0 * (0 * (0 - (-1)) - 1 * 1)
       + 1 * (0 * 1 - (1 - (-1)) * 1) = 0) := by
  omega
