-- Prove2me | solution 1 for WoodallTropicalFarkas.chainColorWeight_ge_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:54:05.415789+00:00
-- url     : https://prove2.me/submissions/8d22406b-5eff-459e-8e12-e485b9fbe82b

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau i c : Int)
    (hi0 : 0 <= i) (hi1 : i <= tau - 1) (hc1 : c <= tau - 1) :
    chainColorWeight tau i c >= chainColorMin tau c := by
  unfold chainColorWeight chainColorMin
  split <;> split <;> split <;> split <;> omega
