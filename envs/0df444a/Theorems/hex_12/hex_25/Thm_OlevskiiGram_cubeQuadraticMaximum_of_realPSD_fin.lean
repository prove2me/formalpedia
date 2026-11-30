-- Prove2me | Theorems.hex_12.hex_25.Thm_OlevskiiGram_cubeQuadraticMaximum_of_realPSD_fin
-- name    : OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:07:13.499975+00:00
-- url     : https://prove2.me/theorems/12256625-1cd0-5756-a368-60fcd9aa3b4a
-- title:
--   Olevskii Gram: cube Quadratic Maximum of real PSD fin
-- statement:
--   Ball--Prodromou in matrix form for a positive semidefinite real symmetric matrix
--   whose eigenvalues are indexed in decreasing order.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1836-L1843
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1836-L1843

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

theorem OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A)
    (hantiEig : Antitone (realSymmetric_isHermitian A hSym).eigenvalues) :
    ∃ x : Fin (m + 1) → ℝ,
      InRealUnitCube x ∧ A.trace ≤ realQuadraticForm A x := by sorry
