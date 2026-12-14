-- Prove2me | solution 4 for H65K.Slab.cell07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:58:44.522257+00:00
-- url     : https://prove2.me/submissions/70bf6085-ed6b-4bab-9ef8-3c4685e998bb

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Arb4.cellOK S 7 = true := by
  first | rfl | decide
