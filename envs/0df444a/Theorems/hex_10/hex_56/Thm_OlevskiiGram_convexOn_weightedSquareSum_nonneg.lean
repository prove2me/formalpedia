-- Prove2me | Theorems.hex_10.hex_56.Thm_OlevskiiGram_convexOn_weightedSquareSum_nonneg
-- name    : OlevskiiGram.convexOn_weightedSquareSum_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:46.213451+00:00
-- url     : https://prove2.me/theorems/1056fe05-6c42-5f97-826c-bc27cd46914d
-- title:
--   Olevskii Gram: convex On weighted Square Sum nonneg
-- statement:
--   A weighted diagonal quadratic form with nonnegative weights is convex.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L189-L215
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L189-L215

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

theorem OlevskiiGram.convexOn_weightedSquareSum_nonneg
    {n : Type*} [Fintype n] (c : n → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ConvexOn ℝ Set.univ (weightedSquareSum c) := by sorry
