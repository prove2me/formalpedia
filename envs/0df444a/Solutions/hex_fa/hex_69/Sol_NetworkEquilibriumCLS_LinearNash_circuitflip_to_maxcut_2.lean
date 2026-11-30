-- Prove2me | solution 2 for NetworkEquilibriumCLS.LinearNash.circuitflip_to_maxcut
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:01:49.397098+00:00
-- url     : https://prove2.me/submissions/10c5d966-9218-4241-8219-0b55b1e034bd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_61.hex_27.Thm_NetworkEquilibriumCLS_LinearNash_circuitflip_to_norflip
import Theorems.hex_70.hex_71.Thm_NetworkEquilibriumCLS_LinearNash_norflip_to_maxcut
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : SearchReduces circuitFlipSearch maxcutSearch :=
  ConstrSOSP.searchReduces_trans _ _ _ circuitflip_to_norflip norflip_to_maxcut
