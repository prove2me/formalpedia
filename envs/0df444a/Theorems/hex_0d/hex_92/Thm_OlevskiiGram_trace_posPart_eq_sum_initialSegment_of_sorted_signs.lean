-- Prove2me | Theorems.hex_0d.hex_92.Thm_OlevskiiGram_trace_posPart_eq_sum_initialSegment_of_sorted_signs
-- name    : OlevskiiGram.trace_posPart_eq_sum_initialSegment_of_sorted_signs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:24.926438+00:00
-- url     : https://prove2.me/theorems/0d92953b-071e-56c6-9075-698881a7c041
-- title:
--   Olevskii Gram: trace pos Part eq sum initial Segment of sorted signs
-- statement:
--   If the CFC positive-part trace is known to be the sum of positive parts of the
--   sorted eigenvalues, then a sign pattern for an initial segment identifies that
--   trace with the initial segment sum.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1483-L1512
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1483-L1512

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

theorem OlevskiiGram.trace_posPart_eq_sum_initialSegment_of_sorted_signs
    {N m : ℕ} (hN : m + 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (htracePosParts :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      (A⁺).trace = ∑ i : Fin N, (hT.eigenvalues hn i)⁺)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (hnonpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ i : Fin N, m + 1 ≤ (i : ℕ) → hT.eigenvalues hn i ≤ 0) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
      finrank_euclideanSpace_fin
    (A⁺).trace = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r) := by sorry
