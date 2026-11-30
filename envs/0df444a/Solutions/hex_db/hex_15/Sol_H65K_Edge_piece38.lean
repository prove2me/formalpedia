-- Prove2me | solution 1 for H65K.Edge.piece38
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T08:30:11.572543+00:00
-- url     : https://prove2.me/submissions/053d8665-af4e-498d-8a8f-acefa21094db

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge

theorem solution :
    H11K.pieceJ E 38 = true := by
  decide +kernel
