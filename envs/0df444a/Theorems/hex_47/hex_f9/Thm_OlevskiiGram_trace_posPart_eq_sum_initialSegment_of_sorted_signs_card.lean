-- Prove2me | Theorems.hex_47.hex_f9.Thm_OlevskiiGram_trace_posPart_eq_sum_initialSegment_of_sorted_signs_card
-- name    : OlevskiiGram.trace_posPart_eq_sum_initialSegment_of_sorted_signs_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:31.065394+00:00
-- url     : https://prove2.me/theorems/47f9bf46-aef0-508a-846d-fee1967969d1
-- title:
--   Olevskii Gram: trace pos Part eq sum initial Segment of sorted signs card
-- statement:
--   For an arbitrary finite coordinate type, a sorted eigenvalue sign pattern
--   identifies the CFC positive-part trace with the nonnegative initial segment.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1558-L1583
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1558-L1583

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

theorem OlevskiiGram.trace_posPart_eq_sum_initialSegment_of_sorted_signs_card
    {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (hN : m + 1 ≤ Fintype.card d)
    (A : Matrix d d ℝ) (hSym : RealSymmetric A)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (hnonpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      ∀ i : Fin (Fintype.card d), m + 1 ≤ (i : ℕ) →
        hT.eigenvalues hn i ≤ 0) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
      finrank_euclideanSpace
    (A⁺).trace = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r) := by sorry
