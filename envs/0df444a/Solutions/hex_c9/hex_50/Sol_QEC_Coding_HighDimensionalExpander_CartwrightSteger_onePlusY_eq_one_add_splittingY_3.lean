-- Prove2me | solution 3 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.onePlusY_eq_one_add_splittingY
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:32.496487+00:00
-- url     : https://prove2.me/submissions/beab614a-7cc1-49ad-bc3a-b1a51af6d57f

import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
import Mathlib.LinearAlgebra.Matrix.Notation
import Definitions.hex_69.hex_a6.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebra
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups RatFunc
theorem solution (P : BasePrime) (r : Rank) :
    onePlusY P r = 1 + splittingY P r := by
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
  | (try unfold onePlusY; try unfold splittingY; first | rfl | ring | abel | norm_num | simp_all | grind)
