-- Prove2me | solution 1 for HKOT23.BHH.tensor_weighted_frame_norm_of_gram_error
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:17.89436+00:00
-- url     : https://prove2.me/submissions/dab23226-ab5b-4c10-9002-09900322d73a

import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_e5.hex_93.Def_HKOT23Verified_HKOT23TensorOperatorCoordinates
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
import Mathlib
import Theorems.hex_ff.hex_b2.Thm_HKOT23_BHH_orthonormalOperatorMatrix_norm
import Theorems.hex_b6.hex_7f.Thm_HKOT23_BHH_weightedFrame_norm_le
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH





theorem rectangularMatrixMap_mul {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    rectangularMatrixMap (A*B)=rectangularMatrixMap A ∘L rectangularMatrixMap B := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm i

theorem rectangularMatrixMap_adjoint {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℂ) : (rectangularMatrixMap B).adjoint=rectangularMatrixMap B.conjTranspose := by
  classical
  unfold rectangularMatrixMap
  rw [← LinearMap.adjoint_toContinuousLinearMap,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

theorem rectangularMatrixMap_square {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) : rectangularMatrixMap B=(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) B := rfl







end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem orthonormalOperatorMatrix_apply {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℂ E) (T : E →L[ℂ] E) (i j : I) :
    orthonormalOperatorMatrix b T i j=inner ℂ (b i) (T (b j)) := by
  rfl





theorem orthonormalOperatorMatrix_sum {E I J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype I] [DecidableEq I] [Fintype J]
    (b : OrthonormalBasis I ℂ E) (T : J → E →L[ℂ] E) :
    orthonormalOperatorMatrix b (∑ j,T j)=∑ j,orthonormalOperatorMatrix b (T j) := by
  ext i j
  simp [Matrix.sum_apply,orthonormalOperatorMatrix_apply]

/-- Tensor products of continuous operators become Kronecker products in
the corresponding tensor orthonormal basis. -/
theorem orthonormalOperatorMatrix_mapL {E F I K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (b : OrthonormalBasis I ℂ E) (c : OrthonormalBasis K ℂ F)
    (S : E →L[ℂ] E) (T : F →L[ℂ] F) :
    orthonormalOperatorMatrix (b.tensorProduct c) (TensorProduct.mapL S T)=
      (orthonormalOperatorMatrix b S).kronecker (orthonormalOperatorMatrix c T) := by
  ext i j
  simp only [orthonormalOperatorMatrix_apply,OrthonormalBasis.tensorProduct_apply',
    TensorProduct.mapL_tmul,TensorProduct.inner_tmul,Matrix.kronecker,Matrix.kroneckerMap_apply]

theorem orthonormalOperatorMatrix_rankOne {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℂ E) (v w : E) :
    orthonormalOperatorMatrix b (InnerProductSpace.rankOne ℂ v w)=
      Matrix.vecMulVec (b.repr v).ofLp (star (b.repr w).ofLp) := by
  ext i j
  simp only [orthonormalOperatorMatrix_apply,InnerProductSpace.rankOne_apply,
    inner_smul_right,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,
    OrthonormalBasis.repr_apply_apply,← inner_conj_symm w (b j)]
  change star (inner ℂ (b j) w)*inner ℂ (b i) v=
    inner ℂ (b i) v*star (inner ℂ (b j) w)
  exact mul_comm _ _

end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH







/-- The weighted frame is the sum of column outer products tensored
with their respective blocks, exactly the expression in BHH16 (79). -/
theorem weightedFrame_eq_sum_kronecker {I J K : Type*} [Fintype J]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ) :
    weightedFrameMatrix B Y=∑ j,(Matrix.vecMulVec (fun i => B i j)
      (fun i => star (B i j))).kronecker (Y j) := by
  ext x y
  simp only [weightedFrameMatrix,Matrix.sum_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Matrix.vecMulVec,Matrix.of_apply]



/-- A Gram error eps bounds the squared synthesis norm by 1+eps. -/
theorem synthesis_norm_sq_le_of_gram_error {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Nonempty J]
    (B : Matrix I J ℂ) (eps : ℝ) (hGram : ‖B.conjTranspose*B-1‖ ≤ eps) :
    ‖rectangularMatrixMap B‖^2 ≤ 1+eps := by
  have hn := ContinuousLinearMap.norm_adjoint_comp_self (rectangularMatrixMap B)
  rw [rectangularMatrixMap_adjoint,← rectangularMatrixMap_mul,rectangularMatrixMap_square,
    Matrix.l2_opNorm_toEuclideanCLM] at hn
  rw [pow_two,← hn]
  calc
    _ = ‖(B.conjTranspose*B-1)+1‖ := by congr 1; abel
    _ ≤ ‖B.conjTranspose*B-1‖+‖(1:Matrix J J ℂ)‖ := norm_add_le _ _
    _ ≤ eps+1 := by
      simpa only [norm_one] using add_le_add hGram (le_refl ‖(1:Matrix J J ℂ)‖)
    _ = 1+eps := add_comm _ _

/-- Weighted-frame estimate with the same prefactor used in BHH16
(75). Its hypotheses are a Gram error and actual block norm bounds. -/
theorem weightedFrame_norm_of_gram_error {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty J]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ)
    (eps C : ℝ) (hGram : ‖B.conjTranspose*B-1‖ ≤ eps)
    (hC : 0 ≤ C) (hY : ∀ j,‖Y j‖ ≤ C) :
    ‖weightedFrameMatrix B Y‖ ≤ (1+eps)*C :=
  (weightedFrame_norm_le B Y C hC hY).trans
    (mul_le_mul_of_nonneg_right (synthesis_norm_sq_le_of_gram_error B eps hGram) hC)

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {E F I K J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [CompleteSpace (E ⊗[ℂ] F)]
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (b : OrthonormalBasis I ℂ E) (c : OrthonormalBasis K ℂ F)
    (v : J → E) (Y : J → F →L[ℂ] F) (eps C : ℝ)
    (hGram : ‖(Matrix.of (fun i j => (b.repr (v j)).ofLp i)).conjTranspose*
      (Matrix.of (fun i j => (b.repr (v j)).ofLp i))-1‖ ≤ eps)
    (hC : 0 ≤ C) (hY : ∀ j,‖Y j‖ ≤ C) :
    ‖∑ j,TensorProduct.mapL (InnerProductSpace.rankOne ℂ (v j) (v j)) (Y j)‖ ≤
      (1+eps)*C := by
  classical
  have he : HKOT23.BHH.orthonormalOperatorMatrix (b.tensorProduct c)
      (∑ j,TensorProduct.mapL (InnerProductSpace.rankOne ℂ (v j) (v j)) (Y j))=
      HKOT23.BHH.weightedFrameMatrix (Matrix.of (fun i j => (b.repr (v j)).ofLp i))
        (fun j => HKOT23.BHH.orthonormalOperatorMatrix c (Y j)) := by
    rw [HKOT23.BHH.orthonormalOperatorMatrix_sum,HKOT23.BHH.weightedFrame_eq_sum_kronecker]
    simp_rw [HKOT23.BHH.orthonormalOperatorMatrix_mapL,HKOT23.BHH.orthonormalOperatorMatrix_rankOne]
    rfl
  rw [← HKOT23.BHH.orthonormalOperatorMatrix_norm (b.tensorProduct c),he]
  apply HKOT23.BHH.weightedFrame_norm_of_gram_error _ _ eps C hGram hC
  intro j
  rw [HKOT23.BHH.orthonormalOperatorMatrix_norm]
  exact hY j
