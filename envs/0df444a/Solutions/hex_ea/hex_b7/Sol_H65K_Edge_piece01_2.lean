-- Prove2me | solution 2 for H65K.Edge.piece01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:54:59.748419+00:00
-- url     : https://prove2.me/submissions/89a1e8a5-7010-4c6d-9962-c138cf24f3ec

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 1 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
