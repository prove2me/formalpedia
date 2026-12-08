-- Prove2me | solution 2 for H65K.Slab.cell06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:46.091477+00:00
-- url     : https://prove2.me/submissions/86305982-0f61-4108-804d-e3af6e91fa9a

import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
theorem solution :
    Arb4.cellOK S 6 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
