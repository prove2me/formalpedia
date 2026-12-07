-- Prove2me | solution 2 for Psi.numN_cons_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:35.183299+00:00
-- url     : https://prove2.me/submissions/4b4a5b8f-bf50-4875-a9fe-4f5fcadd85c2

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi
theorem solution (t : List Bool) : numN (true :: t) = numN t + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
