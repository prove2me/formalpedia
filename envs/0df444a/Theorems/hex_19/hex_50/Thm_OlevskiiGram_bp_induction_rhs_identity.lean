-- Prove2me | Theorems.hex_19.hex_50.Thm_OlevskiiGram_bp_induction_rhs_identity
-- name    : OlevskiiGram.bp_induction_rhs_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:08:57.392585+00:00
-- url     : https://prove2.me/theorems/195055f1-77f2-5772-9538-3c1c25f6f168
-- title:
--   Olevskii Gram: bp induction rhs identity
-- statement:
--   Algebraic identity behind the Ball--Prodromou induction step, right-hand side.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L451-L473
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L451-L473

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

theorem OlevskiiGram.bp_induction_rhs_identity
    (s : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (s i - s (m + 1))) =
      (∑ i ∈ Finset.range m, (s i - s m)) +
        (s m - s (m + 1)) * (m + 1 : ℝ) := by sorry
