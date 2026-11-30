-- Prove2me | solution 1 for OlevskiiGram.matrixToEuclidean_mem_closedConvexHull_rankOneCube_of_loewner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:03:42.646286+00:00
-- url     : https://prove2.me/submissions/edb699be-31b0-481f-8743-4719c5853141

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_33.hex_8f.Thm_OlevskiiGram_supportInequality_from_cfc_posPart_card
import Theorems.hex_82.hex_f0.Thm_OlevskiiGram_inner_matrixToEuclidean_eq_trace_transpose_mul
import Theorems.hex_31.hex_5f.Thm_OlevskiiGram_inner_matrixToEuclidean_realRankOne_eq_realQuadraticForm
import Theorems.hex_59.hex_c1.Thm_OlevskiiGram_matrixToEuclidean_euclideanToMatrix
import Theorems.hex_dc.hex_79.Thm_OlevskiiGram_realQuadraticForm_realSymmPart
import Theorems.hex_bd.hex_07.Thm_OlevskiiGram_realSymmetric_realSymmPart
import Theorems.hex_f6.hex_0a.Thm_OlevskiiGram_trace_transpose_mul_eq_trace_realSymmPart_mul_of_realSymmetric

attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (T : Matrix d d ℝ) (hT : RealSymmetric T)
    (hTbetween : RealLoewnerBetweenZeroAndOne T) :
    matrixToEuclidean T ∈
      closedConvexHull ℝ (realRankOneCubeEuclideanSet d) := by
  classical
  by_contra hnot
  rcases geometric_hahn_banach_point_closed
      (convex_closedConvexHull (𝕜 := ℝ) (s := realRankOneCubeEuclideanSet d))
      (isClosed_closedConvexHull (𝕜 := ℝ) (s := realRankOneCubeEuclideanSet d))
      hnot with ⟨f, u, hTf, hsep⟩
  let y : EuclideanSpace ℝ (d × d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (d × d))).symm f
  let Aflat : EuclideanSpace ℝ (d × d) := -y
  let A : Matrix d d ℝ := euclideanToMatrix Aflat
  rcases supportInequality_from_cfc_posPart_card (realSymmPart A)
      (realSymmetric_realSymmPart A) with ⟨q, hq, hsupport⟩
  have htrace := hsupport T hT hTbetween
  have hflatA : matrixToEuclidean A = Aflat :=
    matrixToEuclidean_euclideanToMatrix Aflat
  have hinnerT_trace :
      inner ℝ Aflat (matrixToEuclidean T) =
        (realSymmPart A * T).trace := by
    rw [← hflatA]
    rw [inner_matrixToEuclidean_eq_trace_transpose_mul]
    exact trace_transpose_mul_eq_trace_realSymmPart_mul_of_realSymmetric A T hT
  have hinnerQ_trace :
      inner ℝ Aflat (matrixToEuclidean (realRankOne q)) =
        realQuadraticForm (realSymmPart A) q := by
    rw [← hflatA]
    rw [inner_matrixToEuclidean_realRankOne_eq_realQuadraticForm]
    exact (realQuadraticForm_realSymmPart A q).symm
  have hinner :
      inner ℝ Aflat (matrixToEuclidean T) ≤
        inner ℝ Aflat (matrixToEuclidean (realRankOne q)) := by
    simpa [hinnerT_trace, hinnerQ_trace] using htrace
  have hA_T :
      inner ℝ Aflat (matrixToEuclidean T) = -f (matrixToEuclidean T) := by
    simp [Aflat, y, InnerProductSpace.toDual_symm_apply]
  have hA_q :
      inner ℝ Aflat (matrixToEuclidean (realRankOne q)) =
        -f (matrixToEuclidean (realRankOne q)) := by
    simp [Aflat, y, InnerProductSpace.toDual_symm_apply]
  have hf_le :
      f (matrixToEuclidean (realRankOne q)) ≤ f (matrixToEuclidean T) := by
    rw [hA_T, hA_q] at hinner
    linarith
  have hqclosed :
      matrixToEuclidean (realRankOne q) ∈
        closedConvexHull ℝ (realRankOneCubeEuclideanSet d) := by
    exact subset_closedConvexHull ⟨realRankOne q, ⟨q, hq, rfl⟩, rfl⟩
  have hsepq :
      u < f (matrixToEuclidean (realRankOne q)) :=
    hsep (matrixToEuclidean (realRankOne q)) hqclosed
  linarith
end OlevskiiGram
