-- Prove2me | solution 2 for H65K.Slab.cell04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:46.076121+00:00
-- url     : https://prove2.me/submissions/ddc2efcd-9f78-47d7-a55b-c5bd025f0928

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
theorem solution :
    Arb4.cellOK S 4 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
