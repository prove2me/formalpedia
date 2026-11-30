-- Prove2me | solution 1 for OlevskiiGram.realSymmetric_cfc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:32:48.926611+00:00
-- url     : https://prove2.me/submissions/8f00c383-6b20-4450-a3d0-4163836ca4f0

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
import Theorems.hex_6d.hex_e6.Thm_OlevskiiGram_realSymmetric_of_isHermitian

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hSym : RealSymmetric A) (f : ℝ → ℝ) :
    RealSymmetric ((realSymmetric_isHermitian A hSym).cfc f) := by
  apply realSymmetric_of_isHermitian
  rw [← Matrix.IsHermitian.cfc_eq]
  exact cfc_predicate f A
end OlevskiiGram
