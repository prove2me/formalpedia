-- Prove2me | Theorems.hex_3c.hex_e8.Thm_OlevskiiGram_realDot_euclidean_eq_inner
-- name    : OlevskiiGram.realDot_euclidean_eq_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:47.969145+00:00
-- url     : https://prove2.me/theorems/3ce86c30-8ff8-526d-ae36-f8452942128f
-- title:
--   Olevskii Gram: real Dot euclidean eq inner
-- statement:
--   The project coordinate dot product agrees with the Euclidean inner product.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L743-L747
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L743-L747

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

theorem OlevskiiGram.realDot_euclidean_eq_inner
    {d : Type*} [Fintype d]
    (x y : EuclideanSpace ℝ d) :
    realDot (fun i => x i) (fun i => y i) = inner ℝ x y := by sorry
