-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_7_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:45.058387+00:00
-- url     : https://prove2.me/submissions/82e7b9f8-773e-46c3-99c4-1d22c55883b0

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 3 7 9 = cubicGateCoefficient 3 7 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
