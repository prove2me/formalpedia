-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm63_s5_8_25_denominators_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:24:33.03257+00:00
-- url     : https://prove2.me/submissions/dba4aee0-b7e0-4a8e-aaeb-28ab1b4f46b3

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    (0 : Int) < 25 - 8 ∧
    (0 : Int) < 25 - 2 * 8 ∧
    8 * 2 < 17 ∧
    0 < 17 * 25 - 8 * 25 - 8 * 17 := by
  omega
