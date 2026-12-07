-- Prove2me | solution 2 for BN.v_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:40.008066+00:00
-- url     : https://prove2.me/submissions/6ee6148e-fe3a-4996-a069-bdae1f8538d4

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
theorem solution (s : ℝ) : v s 1 = -Real.sqrt 2 * s := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
