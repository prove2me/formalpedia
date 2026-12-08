-- Prove2me | solution 2 for H65K.Edge.piece29
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.822524+00:00
-- url     : https://prove2.me/submissions/8514b120-33e5-4c2b-a8dd-ba2831864b9f

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 29 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
