-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_2_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:38.586335+00:00
-- url     : https://prove2.me/submissions/bffeca4d-59ea-497e-a73b-24cfd5cdf75f

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_0e.hex_d1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part01
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 2 6 = cubicGateCoefficient 0 2 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
