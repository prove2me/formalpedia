-- Prove2me | Theorems.hex_2e.hex_a4.Thm_OlevskiiGram_supportInequality_of_cfc_posPart_trace_zero_card
-- name    : OlevskiiGram.supportInequality_of_cfc_posPart_trace_zero_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:35.907621+00:00
-- url     : https://prove2.me/theorems/2ea4eef3-b262-55cd-8c61-05dead5e175f
-- title:
--   Olevskii Gram: support Inequality of cfc pos Part trace zero card
-- statement:
--   If the CFC positive part has zero trace, the support inequality is witnessed by
--   the zero cube vector, for any finite coordinate type.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1628-L1643
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1628-L1643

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

theorem OlevskiiGram.supportInequality_of_cfc_posPart_trace_zero_card
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (hSym : RealSymmetric A)
    (htrace0 : (A⁺).trace = 0) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
