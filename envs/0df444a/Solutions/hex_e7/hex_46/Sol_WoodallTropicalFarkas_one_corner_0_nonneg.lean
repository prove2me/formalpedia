-- Prove2me | solution 1 for WoodallTropicalFarkas.one_corner_0_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:52:45.966224+00:00
-- url     : https://prove2.me/submissions/c07356c3-542f-474d-bd8d-b96672b278e4

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (b1 b2 b3 : Int) (h1 : b1 >= 0) (h2 : b2 >= 0) (h3 : b3 >= 0) :
    b1 + b2 + 2 * b3 >= 0 := by
  omega
