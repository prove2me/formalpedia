-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm19_n3_symmetric_ray_strict_convexity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:04:42.212177+00:00
-- url     : https://prove2.me/submissions/12a50c4f-2cd1-4b8d-94d7-e68547e00237

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int) :
    17 * (17 * p * p - 46 * p * q + 33 * q * q)
      = (17 * p - 23 * q) * (17 * p - 23 * q) + 32 * q * q := by
  grind
