-- Prove2me | solution 4 for H65K.Edge.piece00
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:00:58.407293+00:00
-- url     : https://prove2.me/submissions/57d14c67-6929-470c-90f4-bf3e090d96af

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 0 = true := by
  first | rfl | decide
