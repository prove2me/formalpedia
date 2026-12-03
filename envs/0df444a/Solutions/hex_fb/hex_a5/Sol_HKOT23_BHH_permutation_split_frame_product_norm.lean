-- Prove2me | solution 1 for HKOT23.BHH.permutation_split_frame_product_norm
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:28.077676+00:00
-- url     : https://prove2.me/submissions/e9c7c9eb-872f-460d-92f3-dd75f9c7bb3e

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_a4.hex_95.Thm_HKOT23_BHH_permutation_overlapResidual_norm_le
import Theorems.hex_e6.hex_dc.Thm_HKOT23_BHH_rankOne_tensor_frame_product
import Theorems.hex_d1.hex_55.Thm_HKOT23_BHH_tensor_weighted_frame_norm_of_gram_error
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator

namespace HKOT23.BHH
open InnerProductSpace







noncomputable local instance euclideanTensorComplete (I K : Type*) [Fintype I] [Fintype K] :
    CompleteSpace (EuclideanSpace ℂ I ⊗[ℂ] EuclideanSpace ℂ K) :=
  FiniteDimensional.complete ℂ _











theorem split_frame_product_eq {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (hv : ∀ j,‖v j‖=1) (n ell : ℕ) :
    splitLocalFrame v n ell*(splitPrefixFrame v n ell-splitGlobalFrame v n ell)=
      ∑ j,TensorProduct.mapL (rankOne ℂ (tensorVector (v j) n) (tensorVector (v j) n))
        (overlapResidual v ell j) := by
  exact rankOne_tensor_frame_product v hv n ell







end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete
attribute [local instance] HKOT23.BHH.euclideanTensorComplete

theorem solution {d : ℕ} (hd : 0 < d)
    (r n ell : ℕ) (hn : (r:ℝ)^2 ≤ (d:ℝ)^n) (hell : (r:ℝ)^2 ≤ (d:ℝ)^ell) :
    ‖HKOT23.BHH.splitLocalFrame (HKOT23.BHH.permutationVector d r) n ell*
      (HKOT23.BHH.splitPrefixFrame (HKOT23.BHH.permutationVector d r) n ell-
        HKOT23.BHH.splitGlobalFrame (HKOT23.BHH.permutationVector d r) n ell)‖ ≤
      (1+(r:ℝ)^2/(d:ℝ)^n)*((r:ℝ)^2/(d:ℝ)^ell) := by
  classical
  let I := ((Fin r → Fin d) × (Fin r → Fin d))
  let b := EuclideanSpace.basisFun (Fin n → I) ℂ
  let c := (EuclideanSpace.basisFun (Fin ell → I) ℂ).tensorProduct
    (EuclideanSpace.basisFun I ℂ)
  have hGram : ‖(HKOT23.BHH.permutationChainFrameMatrix d r n).conjTranspose*
      HKOT23.BHH.permutationChainFrameMatrix d r n-1‖ ≤ (r:ℝ)^2/(d:ℝ)^n := by
    rw [HKOT23.BHH.permutationChainFrame_gram hd]
    have hn' : (r:ℝ)^2 ≤ ((d^n:ℕ):ℝ) := by simpa only [Nat.cast_pow] using hn
    simpa only [Nat.cast_pow] using
      HKOT23.BHH.permutation_gram_operator_bound (pow_pos hd n) (HKOT23.BHH.canonicalHaarBasis (d^n)) r hn'
  rw [HKOT23.BHH.split_frame_product_eq _ (HKOT23.BHH.permutationVector_norm_one hd r)]
  apply HKOT23.BHH.tensor_weighted_frame_norm_of_gram_error b c
    (fun j => HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector d r j) n)
    (fun j => HKOT23.BHH.overlapResidual (HKOT23.BHH.permutationVector d r) ell j)
    ((r:ℝ)^2/(d:ℝ)^n) ((r:ℝ)^2/(d:ℝ)^ell)
  · exact hGram
  · positivity
  · exact HKOT23.BHH.permutation_overlapResidual_norm_le hd r ell hell
