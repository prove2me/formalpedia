-- Prove2me | Theorems.hex_0a.hex_78.Thm_OlevskiiGram_activeConstraintCount_ge_card_of_span_top
-- name    : OlevskiiGram.activeConstraintCount_ge_card_of_span_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:41.782412+00:00
-- url     : https://prove2.me/theorems/0a78606f-c853-5051-8435-1b0a78a8f3fd
-- title:
--   Olevskii Gram: active Constraint Count ge card of span top
-- statement:
--   If the active constraints span the whole coordinate space, then at least
--   `dim` constraints are active.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L64-L99
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L64-L99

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

theorem OlevskiiGram.activeConstraintCount_ge_card_of_span_top
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ) (x : n → ℝ)
    (hspan : activeConstraintSpan u x = ⊤) :
    Fintype.card n ≤ activeConstraintCount u x := by sorry
