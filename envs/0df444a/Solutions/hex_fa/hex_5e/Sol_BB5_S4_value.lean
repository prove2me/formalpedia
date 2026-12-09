-- Prove2me | solution 1 for BB5.S4_value
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-09T16:34:54.707014+00:00
-- url     : https://prove2.me/submissions/f7497f86-0d82-43bb-b890-1602748d9832
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver
import Theorems.hex_ca.hex_74.Thm_BB5_S4_lower_bound
import Theorems.hex_06.hex_28.Thm_BB5_S4_upper_bound

theorem solution : FCP.BusyBeaver.BB 4 = 107 :=
  le_antisymm BB5.S4_upper_bound BB5.S4_lower_bound
