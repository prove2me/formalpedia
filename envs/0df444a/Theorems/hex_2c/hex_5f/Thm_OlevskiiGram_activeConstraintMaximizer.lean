-- Prove2me | Theorems.hex_2c.hex_5f.Thm_OlevskiiGram_activeConstraintMaximizer
-- name    : OlevskiiGram.activeConstraintMaximizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:30.230133+00:00
-- url     : https://prove2.me/theorems/2c5fc944-3c45-5a71-ade2-5904d9808b7a
-- title:
--   Olevskii Gram: active Constraint Maximizer
-- statement:
--   The active-constraint maximizer lemma, proved using the perturbation argument.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L825-L838
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L825-L838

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

theorem OlevskiiGram.activeConstraintMaximizer
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hcont : Continuous Φ)
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ) :
    ∃ x₀ : n → ℝ,
      x₀ ∈ constraintPolytope a ∧
      (∀ x : n → ℝ, x ∈ constraintPolytope a → Φ x ≤ Φ x₀) ∧
      activeConstraintSpan a x₀ = ⊤ := by sorry
