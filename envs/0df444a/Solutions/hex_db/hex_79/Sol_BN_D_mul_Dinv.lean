-- Prove2me | solution 1 for BN.D_mul_Dinv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:44.553397+00:00
-- url     : https://prove2.me/submissions/d6abf121-cf40-458c-ae1b-6c84c5252d97

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (x : ℝ) : D x * Dinv x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Dinv, fromThreeCols, b, mul_apply, Fin.sum_univ_three, one_apply,
      Pi.single_apply]
end BN
