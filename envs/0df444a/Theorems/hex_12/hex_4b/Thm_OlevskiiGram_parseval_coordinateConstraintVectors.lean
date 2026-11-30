-- Prove2me | Theorems.hex_12.hex_4b.Thm_OlevskiiGram_parseval_coordinateConstraintVectors
-- name    : OlevskiiGram.parseval_coordinateConstraintVectors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:44.438661+00:00
-- url     : https://prove2.me/theorems/124bcd58-12fa-5d03-b895-522af5fd730a
-- title:
--   Olevskii Gram: parseval coordinate Constraint Vectors
-- statement:
--   The projected standard-basis vectors form a Parseval family when the coordinate
--   rows are orthonormal.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L777-L800
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L777-L800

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

theorem OlevskiiGram.parseval_coordinateConstraintVectors
    {d : Type*} [Fintype d] {m : ℕ}
    (v : Fin (m + 1) → d → ℝ)
    (horth : ∀ i k, realDot (v i) (v k) = if i = k then 1 else 0) :
    ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (coordinateConstraintVectors v j) *
        coordinateConstraintVectors v j i) = x i := by sorry
