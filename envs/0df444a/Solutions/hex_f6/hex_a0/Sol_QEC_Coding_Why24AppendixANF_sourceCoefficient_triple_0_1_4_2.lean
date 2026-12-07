-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:00.96312+00:00
-- url     : https://prove2.me/submissions/f94622b0-85f3-41c3-8e37-e4bc660f7772

import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 1 4 = cubicGateCoefficient 0 1 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
