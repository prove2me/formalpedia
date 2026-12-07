-- Prove2me | solution 2 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_5_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:45.090667+00:00
-- url     : https://prove2.me/submissions/c81b4af3-07bf-435c-bd90-35f465591396

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_0e.hex_dc.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part12
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 3 5 9 = cubicGateCoefficient 3 5 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
