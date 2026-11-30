-- Prove2me | solution 1 for OlevskiiGram.trace_transpose_mul_eq_trace_realSymmPart_mul_of_realSymmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:14:11.393349+00:00
-- url     : https://prove2.me/submissions/9d794a50-1a9f-4118-a0e7-b0b3a6e3dad5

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
import Theorems.hex_69.hex_a5.Thm_OlevskiiGram_trace_mul_eq_trace_transpose_mul_of_realSymmetric_right
import Theorems.hex_d3.hex_f0.Thm_OlevskiiGram_trace_realSymmPart_mul_eq_average

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d]
    (A T : Matrix d d ℝ) (hT : RealSymmetric T) :
    (A.transpose * T).trace = (realSymmPart A * T).trace := by
  rw [trace_realSymmPart_mul_eq_average]
  rw [trace_mul_eq_trace_transpose_mul_of_realSymmetric_right A T hT]
  ring
end OlevskiiGram
