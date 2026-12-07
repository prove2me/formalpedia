-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:00.989308+00:00
-- url     : https://prove2.me/submissions/5882f53e-9b13-4ae7-b120-b2943b00d4e5

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_11.hex_fa.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartA
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 0 5 = quadraticGateCoefficient 0 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
