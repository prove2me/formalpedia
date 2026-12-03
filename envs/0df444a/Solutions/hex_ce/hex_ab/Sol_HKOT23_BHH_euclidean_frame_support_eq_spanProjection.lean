-- Prove2me | solution 1 for HKOT23.BHH.euclidean_frame_support_eq_spanProjection
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:50.071151+00:00
-- url     : https://prove2.me/submissions/6e307d53-957a-4f17-aa4d-9d677163040e

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem spectralSupport_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : (spectralSupport A hA).PosSemidef := by
  classical
  have hd : (Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    split_ifs <;> norm_num
  simpa only [spectralSupport,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same hA.eigenvectorUnitary.val

theorem spectralSupport_idempotent {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    spectralSupport A hA*spectralSupport A hA=spectralSupport A hA := by
  classical
  let D := Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)
  have hd : D*D=D := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  let F := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  exact (F.map_mul' D D).symm.trans (congrArg F hd)



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH





theorem spectralSupport_range {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    LinearMap.range (spectralSupport A hA).mulVecLin=LinearMap.range A.mulVecLin := by
  obtain ⟨R,hR⟩ := spectralSupport_factorization A hA
  apply le_antisymm
  · rintro x ⟨v,rfl⟩
    refine ⟨R.mulVec v,?_⟩
    change A.mulVec (R.mulVec v)=(spectralSupport A hA).mulVec v
    rw [Matrix.mulVec_mulVec,hR]
  · rintro x ⟨v,rfl⟩
    refine ⟨A.mulVec v,?_⟩
    change (spectralSupport A hA).mulVec (A.mulVec v)=A.mulVec v
    rw [Matrix.mulVec_mulVec,spectralSupport_mul]

theorem frame_operator_range {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : Matrix I J ℂ) :
    LinearMap.range (B*B.conjTranspose).mulVecLin=LinearMap.range B.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨v,rfl⟩
    refine ⟨B.conjTranspose.mulVec v,?_⟩
    exact Matrix.mulVec_mulVec v B B.conjTranspose
  · exact Matrix.rank_self_mul_conjTranspose B

/-- The support projection used in the frame bound is exactly the
orthogonal projection onto the span of the frame columns, as required by
BHH16 (55), not an unrelated spectral subspace. -/
theorem frame_support_range {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : Matrix I J ℂ) :
    LinearMap.range (spectralSupport (B*B.conjTranspose)
      (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian).mulVecLin=
        Submodule.span ℂ (Set.range B.col) := by
  rw [spectralSupport_range,frame_operator_range,Matrix.range_mulVecLin]

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace HKOT23.BHH

theorem projection_eq_of_range_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (P Q : E →L[ℂ] E) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : P.range=Q.range) : P=Q := by
  obtain ⟨_,hp⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  obtain ⟨_,hq⟩ := isStarProjection_iff_eq_starProjection_range.mp hQ
  rw [hp,hq]
  congr 1

theorem euclidean_matrix_range {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)) A).range=
      (LinearMap.range A.mulVecLin).map (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm.toLinearMap := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨A*ᵥy.ofLp,⟨y.ofLp,rfl⟩,?_⟩
    exact hy
  · rintro ⟨y,⟨z,hz⟩,hy⟩
    refine ⟨WithLp.toLp 2 z,?_⟩
    change WithLp.toLp 2 (A*ᵥz)=x
    exact (congrArg (WithLp.toLp 2) hz).trans hy



theorem euclidean_frame_support_range {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ))
      (spectralSupport (euclideanFrameColumns v*(euclideanFrameColumns v).conjTranspose)
        (Matrix.posSemidef_self_mul_conjTranspose (euclideanFrameColumns v)).isHermitian)).range=
      Submodule.span ℂ (Set.range v) := by
  rw [euclidean_matrix_range,frame_support_range,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,rfl⟩









end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (HKOT23.BHH.spectralSupport (HKOT23.BHH.euclideanFrameColumns v*(HKOT23.BHH.euclideanFrameColumns v).conjTranspose)
        (Matrix.posSemidef_self_mul_conjTranspose (HKOT23.BHH.euclideanFrameColumns v)).isHermitian)=
      HKOT23.BHH.frameSpanProjection v := by
  apply HKOT23.BHH.projection_eq_of_range_eq
  · have hs : IsStarProjection
        (HKOT23.BHH.spectralSupport (HKOT23.BHH.euclideanFrameColumns v*(HKOT23.BHH.euclideanFrameColumns v).conjTranspose)
          (Matrix.posSemidef_self_mul_conjTranspose (HKOT23.BHH.euclideanFrameColumns v)).isHermitian) := by
      apply isStarProjection_iff'.mpr
      exact ⟨HKOT23.BHH.spectralSupport_idempotent _ _,
        by simpa only [Matrix.star_eq_conjTranspose] using
          (HKOT23.BHH.spectralSupport_posSemidef _ _).isHermitian.eq⟩
    exact hs.map (Matrix.toEuclideanCLM (𝕜 := ℂ))
  · exact HKOT23.BHH.frameSpanProjection_isStarProjection v
  · rw [HKOT23.BHH.euclidean_frame_support_range]
    exact (Submodule.range_starProjection _).symm
