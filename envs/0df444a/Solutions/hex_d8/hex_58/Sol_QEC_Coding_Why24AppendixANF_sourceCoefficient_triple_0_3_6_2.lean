-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_3_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:00.823646+00:00
-- url     : https://prove2.me/submissions/b0ac74df-b80f-4cf6-ac18-d7620d5e0d58

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 3 6 = cubicGateCoefficient 0 3 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
