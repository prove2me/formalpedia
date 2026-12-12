-- Prove2me | solution 1 for C89cBilinearRefinement.thm_c4_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:32:18.632497+00:00
-- url     : https://prove2.me/submissions/7293db39-9fbc-4f4c-bead-a7ddcdd831b4

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (r d : Int) :
    c4_hom r d = -45 * (4 * r ^ 5 - 24 * r ^ 4 * d + 56 * r ^ 3 * d ^ 2
                        - 108 * r ^ 2 * d ^ 3 + 135 * r * d ^ 4 - 18 * d ^ 5) := by
  unfold c4_hom
  grind
