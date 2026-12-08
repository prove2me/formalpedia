-- Prove2me | solution 2 for H65K.Edge.piece38
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.309801+00:00
-- url     : https://prove2.me/submissions/dc9641f0-6f77-487f-a434-6fa41cdb7e32

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 38 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
