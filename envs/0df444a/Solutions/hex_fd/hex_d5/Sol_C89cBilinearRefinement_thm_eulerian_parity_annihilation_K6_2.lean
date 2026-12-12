-- Prove2me | solution 2 for C89cBilinearRefinement.thm_eulerian_parity_annihilation_K6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:31:22.066907+00:00
-- url     : https://prove2.me/submissions/5f064efb-ad9a-4bf4-947e-69dbf12a78b5

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
import Theorems.hex_59.hex_fe.Thm_C89cBilinearRefinement_thm_eulerian_parity_annihilation_universal

open C89cBilinearRefinement

theorem solution (d0 d1 d2 d3 d4 d5 : Bool) :
    eulerianSum [d0, d1, d2, d3, d4, d5] =
      if allEven [d0, d1, d2, d3, d4, d5] then 64 else 0 := by
  exact thm_eulerian_parity_annihilation_universal [d0, d1, d2, d3, d4, d5]
