-- Prove2me | Theorems.hex_23.hex_bf.Thm_OlevskiiGram_supportInequality_from_posNegProjection_and_eigenData
-- name    : OlevskiiGram.supportInequality_from_posNegProjection_and_eigenData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:02:57.315731+00:00
-- url     : https://prove2.me/theorems/23bf98c2-69b2-4c06-bbed-6952df8b17c8
-- title:
--   Olevskii Gram: support Inequality from pos Neg Projection and eigen Data
-- statement:
--   The same support inequality, using the abstract positive/negative spectral-part
--   criterion for the support-function property.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1427-L1447
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1427-L1447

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

theorem OlevskiiGram.supportInequality_from_posNegProjection_and_eigenData
    {d : Type*} [Fintype d] [DecidableEq d]
    (A Apos Aneg Ppos : Matrix d d ℝ)
    (hAeq : A = Apos - Aneg)
    (hAposSym : RealSymmetric Apos) (hAnegSym : RealSymmetric Aneg)
    (hAposPSD : RealPSD Apos) (hAnegPSD : RealPSD Aneg)
    (hPposSym : RealSymmetric Ppos)
    (hPposBetween : RealLoewnerBetweenZeroAndOne Ppos)
    (hApos_mul_Ppos : Apos * Ppos = Apos)
    (hAneg_mul_Ppos : Aneg * Ppos = 0)
    (hdata : HasPositiveEigenCoordinateData A Apos.trace) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
