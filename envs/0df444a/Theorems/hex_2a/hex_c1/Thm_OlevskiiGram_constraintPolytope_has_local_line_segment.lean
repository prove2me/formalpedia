-- Prove2me | Theorems.hex_2a.hex_c1.Thm_OlevskiiGram_constraintPolytope_has_local_line_segment
-- name    : OlevskiiGram.constraintPolytope_has_local_line_segment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:02:56.429717+00:00
-- url     : https://prove2.me/theorems/2ac18f87-e41d-52d1-94a9-4861de25550c
-- title:
--   Olevskii Gram: constraint Polytope has local line segment
-- statement:
--   If a direction annihilates every active constraint, then a small whole segment
--   around the base point remains in the constraint polytope.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L293-L325
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L293-L325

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

theorem OlevskiiGram.constraintPolytope_has_local_line_segment
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x h : n → ℝ)
    (hx : x ∈ constraintPolytope a)
    (hh : ∀ j, |realDot x (a j)| = 1 → realDot h (a j) = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t| ≤ δ → x + t • h ∈ constraintPolytope a := by sorry
