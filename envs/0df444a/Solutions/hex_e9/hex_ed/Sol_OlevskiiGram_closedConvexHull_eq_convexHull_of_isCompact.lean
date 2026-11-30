-- Prove2me | solution 1 for OlevskiiGram.closedConvexHull_eq_convexHull_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:29:56.594252+00:00
-- url     : https://prove2.me/submissions/2c582977-e21b-4b04-8f37-cfbe7d90220d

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
import Theorems.hex_1b.hex_f4.Thm_OlevskiiGram_isClosed_convexHull_of_isCompact

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    closedConvexHull ℝ s = convexHull ℝ s := by
  rw [closedConvexHull_eq_closure_convexHull]
  exact closure_eq_iff_isClosed.mpr (isClosed_convexHull_of_isCompact hs)
end OlevskiiGram
