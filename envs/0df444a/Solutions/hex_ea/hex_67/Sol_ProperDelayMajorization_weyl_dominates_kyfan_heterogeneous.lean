-- Prove2me | solution 1 for ProperDelayMajorization.weyl_dominates_kyfan_heterogeneous
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:22:26.732699+00:00
-- url     : https://prove2.me/submissions/e30aab97-f907-4e4d-8ba2-45cb86d0ace0

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution :
    let gammaKF1 : Int := 1 - 1 - 0
    let gammaKF2 : Int := 2 - (1 + 0) - (0 + 0)
    let gammaW1 : Int := 1 - 0 - 0
    let gammaW2 : Int := (1 - 0 - 0) + (1 - 0 - 0)
    gammaKF1 < gammaW1 ∧ gammaKF2 < gammaW2 := by
  omega
