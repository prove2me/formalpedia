-- Prove2me | Theorems.hex_20.hex_82.Thm_OlevskiiGram_cubeQuadraticMaximum_of_realPSD_fin_sorted_of_trace
-- name    : OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin_sorted_of_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:07:33.039749+00:00
-- url     : https://prove2.me/theorems/20824f2f-f0ff-5fcb-80c4-1dd0132d6574
-- title:
--   Olevskii Gram: cube Quadratic Maximum of real PSD fin sorted of trace
-- statement:
--   Ball--Prodromou cube quadratic maximum from Mathlib's sorted Euclidean spectral
--   data, with the remaining trace-identification hypothesis explicit.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1849-L1862
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1849-L1862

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

theorem OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin_sorted_of_trace
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A)
    (htraceSorted :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
        finrank_euclideanSpace_fin
      A.trace = ∑ i, hT.eigenvalues hn i) :
    ∃ x : Fin (m + 1) → ℝ,
      InRealUnitCube x ∧ A.trace ≤ realQuadraticForm A x := by sorry
