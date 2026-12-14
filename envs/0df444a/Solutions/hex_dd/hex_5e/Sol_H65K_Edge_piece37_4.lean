-- Prove2me | solution 4 for H65K.Edge.piece37
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:08:20.393768+00:00
-- url     : https://prove2.me/submissions/64685b2f-cbae-4e49-a707-439ed713e3a9

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 37 = true := by
  first | rfl | decide
