-- Prove2me | solution 1 for C89cBilinearRefinement.thm_eulerian_parity_annihilation_K6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:31:07.403075+00:00
-- url     : https://prove2.me/submissions/4ceb80b2-c4f1-4d74-a83d-1e7717346fea

import Mathlib
import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
open C89cBilinearRefinement
theorem solution (d0 d1 d2 d3 d4 d5 : Bool) :
    eulerianSum [d0, d1, d2, d3, d4, d5] =
      if allEven [d0, d1, d2, d3, d4, d5] then 64 else 0 := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> cases d5 <;> decide
