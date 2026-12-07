-- Prove2me | solution 2 for Octonion.mul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:40.593767+00:00
-- url     : https://prove2.me/submissions/d8952008-68f0-4789-9464-cb6c79f2eec8

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion
theorem solution (x y : Octonion) : x * y = mul x y := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
