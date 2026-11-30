-- Prove2me | solution 1 for OlevskiiGram.trace_realSymmPart_mul_eq_average
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:08:33.393848+00:00
-- url     : https://prove2.me/submissions/291f79c1-217b-4f4a-855b-65eeea533554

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

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d]
    (A T : Matrix d d ℝ) :
    (realSymmPart A * T).trace =
      ((A * T).trace + (A.transpose * T).trace) / 2 := by
  simp [Matrix.trace, Matrix.mul_apply, realSymmPart, add_mul, div_eq_mul_inv,
    Finset.sum_add_distrib, Finset.sum_mul]
  ring_nf
end OlevskiiGram
