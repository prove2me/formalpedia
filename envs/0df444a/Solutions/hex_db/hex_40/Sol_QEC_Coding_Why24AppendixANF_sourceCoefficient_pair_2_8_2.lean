-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:59.312487+00:00
-- url     : https://prove2.me/submissions/df4c2d5f-a8b1-46d7-b354-f4353d7e9e4d

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_a7.hex_32.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartB
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 2 8 = quadraticGateCoefficient 2 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
