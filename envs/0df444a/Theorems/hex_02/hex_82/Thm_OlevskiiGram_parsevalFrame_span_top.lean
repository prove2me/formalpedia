-- Prove2me | Theorems.hex_02.hex_82.Thm_OlevskiiGram_parsevalFrame_span_top
-- name    : OlevskiiGram.parsevalFrame_span_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:30.575351+00:00
-- url     : https://prove2.me/theorems/0282fa51-3d3b-5336-acf3-da6be87ff86b
-- title:
--   Olevskii Gram: parseval Frame span top
-- statement:
--   A Parseval family spans the whole coordinate space.  This is the frame identity
--   used in the Ball--Prodromou proof.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L18-L31
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L18-L31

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

theorem OlevskiiGram.parsevalFrame_span_top
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i) :
    Submodule.span ℝ (Set.range u) = ⊤ := by sorry
