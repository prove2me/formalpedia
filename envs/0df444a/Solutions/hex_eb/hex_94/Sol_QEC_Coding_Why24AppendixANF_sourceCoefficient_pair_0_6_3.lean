-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:03.824511+00:00
-- url     : https://prove2.me/submissions/77c3c9d0-e2c7-461a-9038-3ecbffed7dca

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_11.hex_fa.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartA
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 0 6 = quadraticGateCoefficient 0 6 := by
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
  | (try unfold sourcePairCoefficient; try unfold quadraticGateCoefficient; first | rfl | ring | abel | norm_num | simp_all | grind)
