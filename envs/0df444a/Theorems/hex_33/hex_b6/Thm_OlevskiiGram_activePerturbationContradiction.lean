-- Prove2me | Theorems.hex_33.hex_b6.Thm_OlevskiiGram_activePerturbationContradiction
-- name    : OlevskiiGram.activePerturbationContradiction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:20:22.294083+00:00
-- url     : https://prove2.me/theorems/33b66cf2-1a41-5652-bae8-87168c2ef0ff
-- title:
--   Olevskii Gram: active Perturbation Contradiction
-- statement:
--   The perturbation contradiction, reduced to the endpoint part after proving
--   there is positive room to move inside the polytope.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L779-L798
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L779-L798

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

theorem OlevskiiGram.activePerturbationContradiction
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ)
    (x₀ : n → ℝ) :
    IsConstraintPolytopeMaximizer a Φ x₀ →
    (∀ x : n → ℝ,
      IsConstraintPolytopeMaximizer a Φ x →
        activeConstraintCount a x ≤ activeConstraintCount a x₀) →
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    False := by sorry
