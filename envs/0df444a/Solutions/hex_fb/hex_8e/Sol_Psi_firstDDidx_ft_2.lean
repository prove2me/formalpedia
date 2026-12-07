-- Prove2me | solution 2 for Psi.firstDDidx_ft
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:03.347557+00:00
-- url     : https://prove2.me/submissions/b3eeacea-19fb-467b-bd8d-162ccd58ac38

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) :
    firstDDidx (false :: true :: r) = (firstDDidx (true :: r)).map (· + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
