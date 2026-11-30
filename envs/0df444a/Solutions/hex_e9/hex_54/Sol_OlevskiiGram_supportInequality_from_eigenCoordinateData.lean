-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_eigenCoordinateData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:45:21.79896+00:00
-- url     : https://prove2.me/submissions/000900c6-d172-4c9f-8f8f-3b2c3750fcb0

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_cd.hex_3e.Thm_OlevskiiGram_supportInequality_from_upperBound_and_eigenCoordinateData

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A Apos : Matrix d d ℝ)
    (hsupport : HasPositivePartSupportFunction A Apos)
    (hdata : HasPositiveEigenCoordinateData A Apos.trace) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  exact supportInequality_from_upperBound_and_eigenCoordinateData A Apos.trace
    (fun G hGsym hGbetween => hsupport.1 G hGsym hGbetween) hdata
end OlevskiiGram
