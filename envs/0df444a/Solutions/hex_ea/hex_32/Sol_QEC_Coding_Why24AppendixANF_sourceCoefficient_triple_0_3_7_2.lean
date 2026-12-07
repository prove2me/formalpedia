-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_3_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:00.776746+00:00
-- url     : https://prove2.me/submissions/3f956bb7-006a-4366-8c6e-6fca1a0e5045

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 3 7 = cubicGateCoefficient 0 3 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
