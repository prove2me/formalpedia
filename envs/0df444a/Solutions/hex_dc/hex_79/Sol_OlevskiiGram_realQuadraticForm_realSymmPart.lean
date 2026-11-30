-- Prove2me | solution 1 for OlevskiiGram.realQuadraticForm_realSymmPart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:16:13.622911+00:00
-- url     : https://prove2.me/submissions/7d169a36-9a84-4674-9a8e-b1245470752d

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
import Theorems.hex_95.hex_91.Thm_OlevskiiGram_realQuadraticForm_transpose
import Theorems.hex_b9.hex_e2.Thm_OlevskiiGram_realQuadraticForm_realSymmPart_eq_average

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d]
    (A : Matrix d d ℝ) (q : d → ℝ) :
    realQuadraticForm (realSymmPart A) q = realQuadraticForm A q := by
  rw [realQuadraticForm_realSymmPart_eq_average]
  rw [realQuadraticForm_transpose]
  ring
end OlevskiiGram
