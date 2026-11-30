-- Prove2me | Theorems.hex_1b.hex_f4.Thm_OlevskiiGram_isClosed_convexHull_of_isCompact
-- name    : OlevskiiGram.isClosed_convexHull_of_isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:34:52.848012+00:00
-- url     : https://prove2.me/theorems/1bf42dc5-9185-5d39-ad80-b2100da2bde6
-- title:
--   Olevskii Gram: is Closed convex Hull of is Compact
-- statement:
--   The convex hull of a compact set in finite-dimensional real space is closed.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1111-L1115
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1111-L1115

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

theorem OlevskiiGram.isClosed_convexHull_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsClosed (convexHull ℝ s) := by sorry
