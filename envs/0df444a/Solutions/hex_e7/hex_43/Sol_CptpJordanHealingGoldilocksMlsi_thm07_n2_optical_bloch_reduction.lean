-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm07_n2_optical_bloch_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:01:26.639827+00:00
-- url     : https://prove2.me/submissions/7fff2094-7723-4d9b-8bef-e74876054ce0

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (g wd2 wp2 : Int) (hsum : wd2 + wp2 = 2) :
    hInfCross4 2 g wd2 wp2 = hInfRad4 2 g := by
  unfold hInfCross4 hInfRad4
  grind
