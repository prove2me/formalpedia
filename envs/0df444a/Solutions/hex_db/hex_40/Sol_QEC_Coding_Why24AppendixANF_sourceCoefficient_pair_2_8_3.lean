-- Prove2me | solution 3 for QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:31.700151+00:00
-- url     : https://prove2.me/submissions/dd880e7d-0b31-4f0c-84d7-1869b861d66a

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_a7.hex_32.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartB
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
theorem solution :
    sourcePairCoefficient 2 8 = quadraticGateCoefficient 2 8 := by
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
