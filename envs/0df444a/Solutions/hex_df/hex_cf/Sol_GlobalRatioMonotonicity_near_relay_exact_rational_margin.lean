-- Prove2me | solution 1 for GlobalRatioMonotonicity.near_relay_exact_rational_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:30:48.057571+00:00
-- url     : https://prove2.me/submissions/ec7047ed-e8fe-4677-b7df-e4cedd605ded

import Mathlib

theorem solution :
    let qLo : Rat := 19 / 20
    let mainBudget : Rat := 1 / 20
    let rhoHi : Rat := 7 / 200
    let mirHi : Rat := 43 / 50
    let restHi : Rat := 1 / 100000
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    qLo - (d1dHi / (1 - rhoHi)) * mainBudget - d1dHi * mirHi - restHi =
      368403499999991201 / 9650000000000000000 := by
  intro qLo mainBudget rhoHi mirHi restHi d1dHi
  simp only [qLo, mainBudget, rhoHi, mirHi, restHi, d1dHi]
  norm_num
