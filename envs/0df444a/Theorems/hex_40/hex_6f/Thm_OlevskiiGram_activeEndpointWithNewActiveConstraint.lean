-- Prove2me | Theorems.hex_40.hex_6f.Thm_OlevskiiGram_activeEndpointWithNewActiveConstraint
-- name    : OlevskiiGram.activeEndpointWithNewActiveConstraint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:27.208685+00:00
-- url     : https://prove2.me/theorems/406f4360-2cce-5805-84c0-f168185be137
-- title:
--   Olevskii Gram: active Endpoint With New Active Constraint
-- statement:
--   Endpoint construction in the active-constraint
--   maximizer lemma.
--
--   All compactness, local-motion, and convexity/maximizer consequences have been
--   separated out. This lemma proves the remaining endpoint/geometric part: from
--   a nonzero feasible perturbation direction, one can find feasible
--   endpoints whose convex combination is the base point, all old active
--   constraints remain active at one endpoint, and one genuinely new constraint
--   becomes active there.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L599-L712
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L599-L712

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

theorem OlevskiiGram.activeEndpointWithNewActiveConstraint
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (x₀ : n → ℝ) :
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    (δ : ℝ) →
    0 < δ →
    (∀ t : ℝ, |t| ≤ δ → x₀ + t • h ∈ constraintPolytope a) →
    ∃ (xPlus xMinus : n → ℝ) (c d : ℝ) (jNew : ι),
      xPlus ∈ constraintPolytope a ∧
      xMinus ∈ constraintPolytope a ∧
      0 < c ∧
      0 < d ∧
      c + d = 1 ∧
      x₀ = c • xPlus + d • xMinus ∧
      (∀ j, |realDot x₀ (a j)| = 1 → |realDot xPlus (a j)| = 1) ∧
      |realDot x₀ (a jNew)| ≠ 1 ∧
      |realDot xPlus (a jNew)| = 1 := by sorry
