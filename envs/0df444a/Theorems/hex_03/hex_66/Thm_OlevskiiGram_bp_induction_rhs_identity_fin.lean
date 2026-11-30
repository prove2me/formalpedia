-- Prove2me | Theorems.hex_03.hex_66.Thm_OlevskiiGram_bp_induction_rhs_identity_fin
-- name    : OlevskiiGram.bp_induction_rhs_identity_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:25.374468+00:00
-- url     : https://prove2.me/theorems/036616b3-77b2-5b29-ac6e-392339b8e687
-- title:
--   Olevskii Gram: bp induction rhs identity fin
-- statement:
--   `Fin`-indexed version of the Ball--Prodromou right-hand induction identity.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L500-L522
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L500-L522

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

theorem OlevskiiGram.bp_induction_rhs_identity_fin
    (s : ℕ → ℝ) (m : ℕ) :
    (∑ i : Fin (m + 1), (s i - s (m + 1))) =
      (∑ i : Fin m, (s i - s m)) +
        (s m - s (m + 1)) * (m + 1 : ℝ) := by sorry
