-- Prove2me | solution 2 for BN.cVec_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:25.396477+00:00
-- url     : https://prove2.me/submissions/d4088051-9dd4-4b08-80e6-b4aaa6f6d97e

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
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
theorem solution (ti x : ℝ) : cVec ti x 2 = truncSq ti x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
