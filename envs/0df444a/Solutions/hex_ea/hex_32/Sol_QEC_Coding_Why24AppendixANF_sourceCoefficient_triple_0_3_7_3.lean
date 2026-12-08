-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_3_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:28.290636+00:00
-- url     : https://prove2.me/submissions/9e3c9c83-4cbe-46e6-9da6-88cc99b244f1

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 3 7 = cubicGateCoefficient 0 3 7 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sourceTripleCoefficient; try unfold cubicGateCoefficient; first | rfl | ring | abel | norm_num | simp_all | grind)
