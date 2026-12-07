-- Prove2me | solution 2 for Psi.firstDDidx_ff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:25.974624+00:00
-- url     : https://prove2.me/submissions/940f3175-a411-4b78-9b67-2078ba33235f

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) : firstDDidx (false :: false :: r) = some 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
