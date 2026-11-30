-- Prove2me | solution 1 for OlevskiiGram.cubeQuadraticMaximum_from_eigenCoordinateData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:30:17.386134+00:00
-- url     : https://prove2.me/submissions/d2ae0db5-2b6f-4508-a963-b9dc317c1b0a

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_2c.hex_6f.Thm_OlevskiiGram_cubeQuadraticMaximum_from_diagonalBP
import Theorems.hex_d6.hex_64.Thm_OlevskiiGram_hasBallProdromouDiagonalModel_of_eigenCoordinateData

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] (A : Matrix d d ℝ) (τ : ℝ)
    (hdata : HasPositiveEigenCoordinateData A τ) :
    ∃ x : d → ℝ, InRealUnitCube x ∧ τ ≤ realQuadraticForm A x :=
  cubeQuadraticMaximum_from_diagonalBP A τ
    (hasBallProdromouDiagonalModel_of_eigenCoordinateData A τ hdata)
end OlevskiiGram
