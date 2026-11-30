-- Prove2me | Theorems.hex_1a.hex_ee.Thm_OlevskiiGram_endpoints_are_maximizers_of_convex_combination
-- name    : OlevskiiGram.endpoints_are_maximizers_of_convex_combination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:47.366968+00:00
-- url     : https://prove2.me/theorems/1aee1f21-df91-5e86-bce6-706712fe518b
-- title:
--   Olevskii Gram: endpoints are maximizers of convex combination
-- statement:
--   If a maximizer is a genuine convex combination of two feasible endpoints, then
--   both endpoints are maximizers.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L465-L491
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L465-L491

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

theorem OlevskiiGram.endpoints_are_maximizers_of_convex_combination
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    {x₀ xPlus xMinus : n → ℝ} {c d : ℝ}
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ)
    (hx₀max : IsConstraintPolytopeMaximizer a Φ x₀)
    (hxPlus : xPlus ∈ constraintPolytope a)
    (hxMinus : xMinus ∈ constraintPolytope a)
    (hc : 0 < c) (hd : 0 < d) (hcd : c + d = 1)
    (hcomb : x₀ = c • xPlus + d • xMinus) :
    IsConstraintPolytopeMaximizer a Φ xPlus ∧
      IsConstraintPolytopeMaximizer a Φ xMinus := by sorry
