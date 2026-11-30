-- Prove2me | Theorems.hex_2c.hex_6f.Thm_OlevskiiGram_cubeQuadraticMaximum_from_diagonalBP
-- name    : OlevskiiGram.cubeQuadraticMaximum_from_diagonalBP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:53:21.038124+00:00
-- url     : https://prove2.me/theorems/2c6fe6b6-2d69-5a30-806a-1432ee53940f
-- title:
--   Olevskii Gram: cube Quadratic Maximum from diagonal BP
-- statement:
--   Ball--Prodromou implies the cube quadratic maximum once the positive spectral
--   subspace has been expressed in diagonal coordinates.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L691-L707
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L691-L707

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

theorem OlevskiiGram.cubeQuadraticMaximum_from_diagonalBP
    {d : Type*} [Fintype d] (A : Matrix d d ℝ) (τ : ℝ)
    (hmodel : HasBallProdromouDiagonalModel A τ) :
    ∃ x : d → ℝ, InRealUnitCube x ∧ τ ≤ realQuadraticForm A x := by sorry
