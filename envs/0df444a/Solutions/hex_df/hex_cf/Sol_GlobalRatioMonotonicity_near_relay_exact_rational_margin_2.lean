-- Prove2me | solution 2 for GlobalRatioMonotonicity.near_relay_exact_rational_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:37:43.724002+00:00
-- url     : https://prove2.me/submissions/f5edf4e4-c7c8-438b-bbda-1122213a54cd

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution :
    let qLo : Rat := 19 / 20
    let mainBudget : Rat := 1 / 20
    let rhoHi : Rat := 7 / 200
    let mirHi : Rat := 43 / 50
    let restHi : Rat := 1 / 100000
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    qLo - (d1dHi / (1 - rhoHi)) * mainBudget - d1dHi * mirHi - restHi =
      368403499999991201 / 9650000000000000000 := by
  grind
