-- Prove2me | Theorems.hex_08.hex_18.Thm_OlevskiiGram_convexOn_constraintPolytope_weightedSquareSum_nonneg
-- name    : OlevskiiGram.convexOn_constraintPolytope_weightedSquareSum_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:55.605599+00:00
-- url     : https://prove2.me/theorems/08187e4b-8c01-5d64-9f30-481ca0e14419
-- title:
--   Olevskii Gram: convex On constraint Polytope weighted Square Sum nonneg
-- statement:
--   The same convexity statement restricted to a constraint polytope, in the exact
--   shape needed by `activeConstraintMaximizer`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L221-L227
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L221-L227

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram

theorem OlevskiiGram.convexOn_constraintPolytope_weightedSquareSum_nonneg
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ) (c : n → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ConvexOn ℝ (constraintPolytope u) (weightedSquareSum c) := by sorry
