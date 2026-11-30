-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.inverse_beta_positive_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:58:50.828725+00:00
-- url     : https://prove2.me/submissions/190c0c37-f352-4255-81c1-140d5ca2a5de

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_6c.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_sum
import Theorems.hex_86.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_Mr_mul
import Theorems.hex_5c.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_bvec_vecMul
import Theorems.hex_17.hex_e3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_inv_mul_self__c67bd83bcd03
import Theorems.hex_45.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_inv_mul
import Theorems.hex_36.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_beJ_eq
import Theorems.hex_61.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_coordinate_matrix_mul_unitary
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open RInvCB
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : RInvBetaP := by
  intro k r z g S _ hS d
  have hS' : S ∈ UH (Hpk k r) := hS
  have e1 : Mr k r (C0 k r z (g * S)) (fun l => bvec (d l)) =
      Mr k r (C0 k r z g) (fun l => ∑ j, S j (d l) • bvec j) * (S⁻¹)ᵀ := by
    rw [Mr_mul, coordinate_matrix_mul_unitary z g S hS']
    congr 1
    funext l
    have : (∑ j, S j (d l) • bvec j : Fin (2 * r + k + 1) → ℂ) = bvec (d l) ᵥ* Sᵀ := by
      rw [bvec_vecMul]; rfl
    rw [this, Matrix.vecMul_vecMul, ← Matrix.transpose_mul, inv_mul_self' hS', Matrix.transpose_one,
      Matrix.vecMul_one]
  rw [beJ_eq z (g * S), e1, Matrix.det_mul, det_Mr_sum, Matrix.det_transpose]
  have e2 : ∀ J ∈ jSetR k r, beJ k r z g J * (S.submatrix J d).det =
      (Matrix.of fun l l' => S (J l') (d l)).det * (Mr k r (C0 k r z g) (fun l => bvec (J l))).det := by
    intro J _
    rw [beJ_eq, mul_comm]
    congr 1
    rw [← Matrix.det_transpose]
    rfl
  rw [Finset.sum_congr rfl e2]
  have key : ∀ X : ℂ, X = S.det * (X * (S⁻¹).det) := fun X => by
    rw [mul_comm X, ← mul_assoc, mul_comm S.det, det_inv_mul hS', one_mul]
  exact key _
end Formalism.FourierDecayAlt.P.CutMP
