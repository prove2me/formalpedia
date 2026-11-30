-- Prove2me | solution 1 for OlevskiiGram.realPSD_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:35:24.138029+00:00
-- url     : https://prove2.me/submissions/5e21af1a-d416-4510-b953-718b4fa2af50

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
    {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) :
    RealSymmetric A → RealPSD A → A.PosSemidef := by
  intro hSym hPSD
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (realSymmetric_isHermitian A hSym) ?_
  intro x
  have hx := hPSD x
  simpa [realQuadraticForm, dotProduct, Matrix.vecMul, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm] using hx
end OlevskiiGram
