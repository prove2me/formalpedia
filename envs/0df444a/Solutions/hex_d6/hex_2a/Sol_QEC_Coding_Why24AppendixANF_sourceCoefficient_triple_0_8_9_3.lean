-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_8_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:28.056044+00:00
-- url     : https://prove2.me/submissions/ca8a3dba-85e1-4744-a7de-2d8cd751f864

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_52.hex_37.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part04
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 8 9 = cubicGateCoefficient 0 8 9 := by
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
