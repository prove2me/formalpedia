-- Prove2me | solution 2 for Light.Compiler.length_epilogue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:44.042587+00:00
-- url     : https://prove2.me/submissions/43dfeaa1-4f50-477a-a02d-eb55ab283700

import Definitions.hex_4d.hex_f8.Def_Submission_ThreeSumApsp_Lang_Syntax
import Definitions.hex_ae.hex_87.Def_Submission_ThreeSumApsp_Machine_Steps
import Mathlib.Data.Nat.Digits.Defs
import Definitions.hex_4a.hex_f7.Def_Submission_ThreeSumApsp_Lang_Compiler_StatementCode
set_option autoImplicit false
section
open Light Light.Compiler
open EndStatement (Instr)
theorem solution (G : CodeLayout) : (epilogue G).length = epilogueSize := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
