-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:28.683063+00:00
-- url     : https://prove2.me/submissions/e1e21f2b-9dc0-4cce-bba2-75e68329cdad

import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourceTripleCoefficient 0 1 5 = cubicGateCoefficient 0 1 5 := by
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
