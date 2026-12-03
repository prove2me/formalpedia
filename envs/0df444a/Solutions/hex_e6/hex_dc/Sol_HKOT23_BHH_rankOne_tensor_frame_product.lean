-- Prove2me | solution 1 for HKOT23.BHH.rankOne_tensor_frame_product
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:58.847877+00:00
-- url     : https://prove2.me/submissions/46127b07-b0da-4fb2-a0c0-ca2d61541f51

import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
import Theorems.hex_0c.hex_a3.Thm_HKOT23_BHH_overlapResidual_eq_projector_products
import Theorems.hex_48.hex_1f.Thm_HKOT23_BHH_tensor_frame_product_expansion
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (hv : ∀ j,‖v j‖=1) (n ell : ℕ) :
    let A := fun j => InnerProductSpace.rankOne ℂ (HKOT23.BHH.tensorVector (v j) n) (HKOT23.BHH.tensorVector (v j) n)
    let B := fun j => InnerProductSpace.rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v j) ell)
    let C := fun j => InnerProductSpace.rankOne ℂ (v j) (v j)
    (∑ j,TensorProduct.mapL (1:EuclideanSpace ℂ (Fin n → I) →L[ℂ]
        EuclideanSpace ℂ (Fin n → I)) (TensorProduct.mapL (B j) (C j)))*
      ((∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (1:EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)))-
        (∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (C i))))=
      ∑ i,TensorProduct.mapL (A i) (HKOT23.BHH.overlapResidual v ell i) := by
  classical
  dsimp only
  simp_rw [HKOT23.BHH.overlapResidual_eq_projector_products]
  apply HKOT23.BHH.tensor_frame_product_expansion
  intro i
  exact (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) (hv i)).isIdempotentElem
