-- Prove2me | solution 1 for OlevskiiGram.matrixInner_realRankOne_eq_realQuadraticForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:29:21.885376+00:00
-- url     : https://prove2.me/submissions/d8e8faa2-39ff-48af-b65f-2cc1b9b48b38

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
    (A : Matrix n n ℝ) (q : n → ℝ) :
    letI := Matrix.toMatrixInnerProductSpace
      (1 : Matrix n n ℝ) Matrix.PosSemidef.one
    inner ℝ A (realRankOne q) = realQuadraticForm A q := by
  change (realRankOne q * (1 : Matrix n n ℝ) * star A).trace =
    realQuadraticForm A q
  rw [realMatrix_star_eq_transpose A]
  rw [Matrix.trace_mul_cycle]
  simp [realRankOne, realQuadraticForm, Matrix.trace, Matrix.mul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring
end OlevskiiGram
