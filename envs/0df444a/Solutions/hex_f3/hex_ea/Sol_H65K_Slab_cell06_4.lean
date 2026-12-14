-- Prove2me | solution 4 for H65K.Slab.cell06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:58:44.580691+00:00
-- url     : https://prove2.me/submissions/0e381fbd-8207-4089-9977-710a54822bf8

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Arb4.cellOK S 6 = true := by
  first | rfl | decide
