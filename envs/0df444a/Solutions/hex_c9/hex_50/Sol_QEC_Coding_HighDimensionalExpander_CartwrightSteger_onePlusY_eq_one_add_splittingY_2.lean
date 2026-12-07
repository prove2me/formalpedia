-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.onePlusY_eq_one_add_splittingY
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:59.788305+00:00
-- url     : https://prove2.me/submissions/0861d0b5-ad46-4741-bade-db63c9d9acd4

import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
import Mathlib.LinearAlgebra.Matrix.Notation
import Definitions.hex_69.hex_a6.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebra
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups RatFunc
theorem solution (P : BasePrime) (r : Rank) :
    onePlusY P r = 1 + splittingY P r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
