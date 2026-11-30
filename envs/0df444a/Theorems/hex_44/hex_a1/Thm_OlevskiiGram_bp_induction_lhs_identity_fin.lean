-- Prove2me | Theorems.hex_44.hex_a1.Thm_OlevskiiGram_bp_induction_lhs_identity_fin
-- name    : OlevskiiGram.bp_induction_lhs_identity_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:01.932346+00:00
-- url     : https://prove2.me/theorems/44a1e60a-4ef5-515d-9c42-f1fc0422ee5b
-- title:
--   Olevskii Gram: bp induction lhs identity fin
-- statement:
--   `Fin`-indexed version of the Ball--Prodromou left-hand induction identity.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L478-L495
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L478-L495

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

theorem OlevskiiGram.bp_induction_lhs_identity_fin
    (s : ℕ → ℝ) {m : ℕ} (x : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), (s i - s (m + 1)) * x i ^ 2) =
      (∑ i : Fin m, (s i - s m) * x i.castSucc ^ 2) +
        (s m - s (m + 1)) *
          (∑ i : Fin (m + 1), x i ^ 2) := by sorry
