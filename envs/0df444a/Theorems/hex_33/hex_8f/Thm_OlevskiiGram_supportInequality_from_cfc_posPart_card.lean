-- Prove2me | Theorems.hex_33.hex_8f.Thm_OlevskiiGram_supportInequality_from_cfc_posPart_card
-- name    : OlevskiiGram.supportInequality_from_cfc_posPart_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:38.418195+00:00
-- url     : https://prove2.me/theorems/338f7402-011f-5b47-b3c9-d72e1362ff5e
-- title:
--   Olevskii Gram: support Inequality from cfc pos Part card
-- statement:
--   Ball--Prodromou plus the CFC positive part gives the support inequality for
--   every real symmetric test matrix on an arbitrary finite coordinate type.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1649-L1673
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1649-L1673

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

theorem OlevskiiGram.supportInequality_from_cfc_posPart_card
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (hSym : RealSymmetric A) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
