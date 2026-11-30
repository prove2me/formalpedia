-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_upperBound_and_eigenCoordinateData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:38:09.045247+00:00
-- url     : https://prove2.me/submissions/7753e8d5-f8d9-4fa9-be11-dac644681747

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_f9.hex_03.Thm_OlevskiiGram_cubeQuadraticMaximum_from_eigenCoordinateData

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (τ : ℝ)
    (hupper : ∀ G : Matrix d d ℝ,
      RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
        (A * G).trace ≤ τ)
    (hdata : HasPositiveEigenCoordinateData A τ) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  rcases cubeQuadraticMaximum_from_eigenCoordinateData A τ hdata with
    ⟨x, hcube, hx⟩
  refine ⟨x, hcube, ?_⟩
  intro G hGsym hGbetween
  exact (hupper G hGsym hGbetween).trans hx
end OlevskiiGram
