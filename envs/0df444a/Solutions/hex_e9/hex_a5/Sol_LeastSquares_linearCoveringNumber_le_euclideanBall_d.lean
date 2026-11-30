-- Prove2me | solution 1 for LeastSquares.linearCoveringNumber_le_euclideanBall_d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:35.413823+00:00
-- url     : https://prove2.me/submissions/98eb0074-a0a4-4175-abe6-f1f1ec3b0d08

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_8b.hex_6c.Thm_LeastSquares_linearCoveringNumber_eq_euclidean
import Theorems.hex_b9.hex_7b.Thm_LeastSquares_designMatrixRange_finrank_eq_of_injective
import Theorems.hex_91.hex_d9.Thm_LeastSquares_exists_linearIsometryEquiv_of_finrank_eq
import Theorems.hex_81.hex_3f.Thm_LeastSquares_submodule_closedBall_eq_inter
import Theorems.hex_9c.hex_2b.Thm_LeastSquares_LinearIsometryEquiv_image_closedBall
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_79.hex_15.Thm_coveringNumber_image_le_of_nonexpansive
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ}
    (hinj : Function.Injective (designMatrixMul x)) :
    linearCoveringNumber n d s δ x ≤
    coveringNumber (s * Real.sqrt n) (Metric.closedBall 0 (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin d))) := by
  -- Step 1: Use linearCoveringNumber_eq_euclidean
  rw [linearCoveringNumber_eq_euclidean hn x]
  -- Step 2: Get the d-dimensional subspace V = range(X)
  let V := designMatrixRangeSubmodule x
  have hV_finrank : Module.finrank ℝ V = d := designMatrixRange_finrank_eq_of_injective x hinj
  -- Step 3: Get the isometric equivalence V ≃ₗᵢ ℝ^d
  obtain ⟨e⟩ := exists_linearIsometryEquiv_of_finrank_eq hd V hV_finrank
  -- Step 4: Show euclideanLocalizedBall = B(0, δ√n) ∩ V (as sets in ℝ^n)
  have hlocalized_eq : euclideanLocalizedBall n d δ x =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * Real.sqrt n) ∩ V := by
    unfold euclideanLocalizedBall euclideanBallOrigin designMatrixRange V designMatrixRangeSubmodule
    ext v
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_range,
               SetLike.mem_coe, LinearMap.mem_range]
    tauto
  rw [hlocalized_eq]
  -- Step 5: The ball ∩ V equals the image of the ball in V under the inclusion
  have hinter_eq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * Real.sqrt n) ∩ (V : Set _) =
      V.subtypeL '' (Metric.closedBall (0 : V) (δ * Real.sqrt n)) := by
    rw [submodule_closedBall_eq_inter]
  rw [hinter_eq]
  -- Step 6: Use that ball ∩ V = (V.subtypeL ∘ e.symm) '' ball_d
  -- The composition V.subtypeL ∘ e.symm is an isometric embedding ℝ^d → ℝ^n
  -- e.symm maps ball_d to ball_V
  have he_symm_ball : e.symm '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ * Real.sqrt n)) =
      Metric.closedBall (0 : V) (δ * Real.sqrt n) := by
    rw [e.symm.image_closedBall 0 (δ * Real.sqrt n), e.symm.map_zero]
  -- So V.subtypeL '' ball_V = V.subtypeL '' (e.symm '' ball_d)
  rw [← he_symm_ball, ← Set.image_comp]
  -- The composition f = V.subtypeL ∘ e.symm is an isometric embedding
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) := V.subtypeL ∘ e.symm
  have hf_isometry : Isometry f := by
    apply Isometry.comp
    · intro v w
      simp only [Submodule.subtypeL_apply]
      rfl
    · exact e.symm.isometry
  -- For an isometric embedding, covering number of image ≤ covering number of source
  -- (any ε-net for source maps to an ε-net for image with same or smaller cardinality)
  -- Use nonexpansive lemma since isometry implies nonexpansive (dist equality implies ≤)
  classical
  apply coveringNumber_image_le_of_nonexpansive (fun x y => le_of_eq (hf_isometry.dist_eq x y))
end LeastSquares
