-- Prove2me | Theorems.hex_27.hex_1b.Thm_OlevskiiGram_exists_constraintPolytope_maximizer
-- name    : OlevskiiGram.exists_constraintPolytope_maximizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:42.033175+00:00
-- url     : https://prove2.me/theorems/271b8c41-3ccd-5e95-a075-1db86aa3c8ca
-- title:
--   Olevskii Gram: exists constraint Polytope maximizer
-- statement:
--   A continuous function on the constraint polytope attains its maximum.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L377-L388
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L377-L388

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

theorem OlevskiiGram.exists_constraintPolytope_maximizer
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hcont : Continuous Φ) :
    ∃ x₀ : n → ℝ,
      x₀ ∈ constraintPolytope a ∧
      ∀ x : n → ℝ, x ∈ constraintPolytope a → Φ x ≤ Φ x₀ := by sorry
