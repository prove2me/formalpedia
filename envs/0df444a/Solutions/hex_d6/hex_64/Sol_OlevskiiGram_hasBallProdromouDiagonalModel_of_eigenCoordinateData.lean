-- Prove2me | solution 1 for OlevskiiGram.hasBallProdromouDiagonalModel_of_eigenCoordinateData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:53:25.598153+00:00
-- url     : https://prove2.me/submissions/608d1752-53e7-4a40-a3b4-988f88e75abf

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_12.hex_4b.Thm_OlevskiiGram_parseval_coordinateConstraintVectors
import Theorems.hex_b4.hex_e9.Thm_OlevskiiGram_realQuadraticForm_ambientOfEigenCoordinates
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] (A : Matrix d d ℝ) (τ : ℝ)
    (hdata : HasPositiveEigenCoordinateData A τ) :
    HasBallProdromouDiagonalModel A τ := by
  classical
  rcases hdata with ⟨m, v, s, horth, heigen, hanti, hs_last, htrace⟩
  refine ⟨m, coordinateConstraintVectors v, s, ?_, hanti, hs_last, htrace, ?_⟩
  · exact parseval_coordinateConstraintVectors v horth
  · intro w
    have hamb :
        (fun j => realDot w (coordinateConstraintVectors v j)) =
          ambientOfEigenCoordinates v w := by
      funext j
      simp [coordinateConstraintVectors, ambientOfEigenCoordinates, realDot]
    rw [hamb]
    exact realQuadraticForm_ambientOfEigenCoordinates A v s horth heigen w
end OlevskiiGram
