-- Prove2me | solution 1 for OlevskiiGram.isCompact_convexHull_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:15:41.776157+00:00
-- url     : https://prove2.me/submissions/d31dbf7c-3511-4785-b8c8-596b3d4780f4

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
import Theorems.hex_f1.hex_07.Thm_OlevskiiGram_isCompact_barycentricImageSet
import Theorems.hex_72.hex_71.Thm_OlevskiiGram_convexHull_eq_finiteBarycentricHull

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rw [convexHull_eq_finiteBarycentricHull]
  rw [finiteBarycentricHull]
  exact isCompact_iUnion fun k => isCompact_barycentricImageSet hs k.1
end OlevskiiGram
