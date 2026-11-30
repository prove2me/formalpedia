-- Prove2me | Theorems.hex_27.hex_d9.Thm_OlevskiiGram_exists_parseval_weightedSquareSum_maximizer
-- name    : OlevskiiGram.exists_parseval_weightedSquareSum_maximizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:59:02.240142+00:00
-- url     : https://prove2.me/theorems/27d9d6f6-a1fb-51ee-9ed0-c5006fc66359
-- title:
--   Olevskii Gram: exists parseval weighted Square Sum maximizer
-- statement:
--   For a Parseval family, every nonnegative weighted diagonal quadratic has a
--   maximizer on the constraint polytope whose active constraints span and whose
--   norm has the Ball--Prodromou lower bound.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L234-L254
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L234-L254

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

theorem OlevskiiGram.exists_parseval_weightedSquareSum_maximizer
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (c : n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ w : n → ℝ,
      w ∈ constraintPolytope u ∧
      (∀ y : n → ℝ, y ∈ constraintPolytope u →
        weightedSquareSum c y ≤ weightedSquareSum c w) ∧
      activeConstraintSpan u w = ⊤ ∧
      (Fintype.card n : ℝ) ≤ realDot w w := by sorry
