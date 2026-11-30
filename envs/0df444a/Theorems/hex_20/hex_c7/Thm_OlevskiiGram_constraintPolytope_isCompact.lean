-- Prove2me | Theorems.hex_20.hex_c7.Thm_OlevskiiGram_constraintPolytope_isCompact
-- name    : OlevskiiGram.constraintPolytope_isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:36.164041+00:00
-- url     : https://prove2.me/theorems/20c77dfe-9c22-5274-b9b6-c4712b88b94e
-- title:
--   Olevskii Gram: constraint Polytope is Compact
-- statement:
--   Under the spanning hypothesis, the constraint polytope is compact.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L367-L374
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L367-L374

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

theorem OlevskiiGram.constraintPolytope_isCompact
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤) :
    IsCompact (constraintPolytope a) := by sorry
