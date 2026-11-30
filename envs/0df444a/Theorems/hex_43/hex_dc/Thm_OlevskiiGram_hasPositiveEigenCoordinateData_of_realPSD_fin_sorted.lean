-- Prove2me | Theorems.hex_43.hex_dc.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_realPSD_fin_sorted
-- name    : OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:23.927438+00:00
-- url     : https://prove2.me/theorems/43dcc034-52cf-5a6a-a8d8-48bbb5080cdb
-- title:
--   Olevskii Gram: has Positive Eigen Coordinate Data of real PSD fin sorted
-- statement:
--   Mathlib's sorted Euclidean spectral data gives the positive eigen-coordinate data.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1105-L1110
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1105-L1110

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

theorem OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin_sorted
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A) :
    HasPositiveEigenCoordinateData A A.trace := by sorry
