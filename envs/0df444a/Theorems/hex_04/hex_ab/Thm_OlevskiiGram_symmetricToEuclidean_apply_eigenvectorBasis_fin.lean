-- Prove2me | Theorems.hex_04.hex_ab.Thm_OlevskiiGram_symmetricToEuclidean_apply_eigenvectorBasis_fin
-- name    : OlevskiiGram.symmetricToEuclidean_apply_eigenvectorBasis_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:53:20.041327+00:00
-- url     : https://prove2.me/theorems/04ab8d8f-3c52-4b31-ba37-8638668545ef
-- title:
--   Olevskii Gram: symmetric To Euclidean apply eigenvector Basis fin
-- statement:
--   Mathlib's sorted self-adjoint eigenbasis consists of eigenvectors for
--   `A.toEuclideanLin`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L954-L964
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L954-L964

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

theorem OlevskiiGram.symmetricToEuclidean_apply_eigenvectorBasis_fin
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (i : Fin (m + 1)) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    A.toEuclideanLin (hT.eigenvectorBasis hn i) =
      (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i := by sorry
