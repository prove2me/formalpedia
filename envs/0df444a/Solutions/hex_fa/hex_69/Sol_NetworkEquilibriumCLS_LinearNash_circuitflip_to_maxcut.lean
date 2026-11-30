-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.circuitflip_to_maxcut
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:40:21.098597+00:00
-- url     : https://prove2.me/submissions/8471ae14-435a-48d3-86ab-5e0a882dc0c0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ba.hex_fc.Thm_NetworkEquilibriumCLS_LinearNash_circuitflip_to_nodemaxcut
import Theorems.hex_0c.hex_82.Thm_NetworkEquilibriumCLS_LinearNash_nodemaxcut_to_maxcut
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces circuitFlipSearch maxcutSearch :=
  ConstrSOSP.searchReduces_trans _ _ _ circuitflip_to_nodemaxcut nodemaxcut_to_maxcut
