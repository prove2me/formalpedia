-- Prove2me | solution 1 for OlevskiiGram.matrixInner_eq_trace_transpose_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:28:13.936616+00:00
-- url     : https://prove2.me/submissions/934691db-3432-498f-aec4-08cea620cf13

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_18.hex_f0.Thm_OlevskiiGram_realMatrix_star_eq_transpose

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A G : Matrix n n ℝ) :
    letI := Matrix.toMatrixInnerProductSpace
      (1 : Matrix n n ℝ) Matrix.PosSemidef.one
    inner ℝ A G = (A.transpose * G).trace := by
  change (G * (1 : Matrix n n ℝ) * star A).trace = (A.transpose * G).trace
  rw [realMatrix_star_eq_transpose A]
  rw [Matrix.trace_mul_cycle]
  simp
end OlevskiiGram
