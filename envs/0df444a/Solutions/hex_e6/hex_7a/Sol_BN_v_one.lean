-- Prove2me | solution 1 for BN.v_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:13:08.714205+00:00
-- url     : https://prove2.me/submissions/5b7c5141-fae7-40a2-ac55-1a4d1ee72cef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.v_zero

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (s : ℝ) : v s 1 = -Real.sqrt 2 * s := by simp [v]
end BN
