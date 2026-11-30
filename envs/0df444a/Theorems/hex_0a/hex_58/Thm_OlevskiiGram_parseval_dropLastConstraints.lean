-- Prove2me | Theorems.hex_0a.hex_58.Thm_OlevskiiGram_parseval_dropLastConstraints
-- name    : OlevskiiGram.parseval_dropLastConstraints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:05:45.01513+00:00
-- url     : https://prove2.me/theorems/0a587927-6b3b-542e-9b4e-f1c9b3a1d797
-- title:
--   Olevskii Gram: parseval drop Last Constraints
-- statement:
--   Truncating the final coordinate preserves the Parseval identity.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L365-L375
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L365-L375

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

theorem OlevskiiGram.parseval_dropLastConstraints
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i) :
    ∀ x : Fin m → ℝ, ∀ i,
      (∑ j, realDot x (dropLastConstraints u j) *
        dropLastConstraints u j i) = x i := by sorry
