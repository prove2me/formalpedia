-- Prove2me | solution 2 for Light.Compiler.width_mainStmt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:51.797212+00:00
-- url     : https://prove2.me/submissions/eff5f79e-1998-4bbb-ba5a-2900857d8188

import Definitions.hex_c7.hex_1b.Def_Submission_ThreeSumApsp_Lang_Compiler_Dispatcher
import Definitions.hex_a8.hex_50.Def_Submission_ThreeSumApsp_Lang_Compiler_ProgramCode
set_option autoImplicit false
section
open ThreeSumApsp.WordRam
open Light Light.Compiler
open EndStatement (Instr)
theorem solution (p0 : ℕ) : (mainStmt p0).width = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
