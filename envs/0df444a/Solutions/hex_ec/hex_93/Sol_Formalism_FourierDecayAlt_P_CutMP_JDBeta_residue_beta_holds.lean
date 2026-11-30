-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JDBeta.residue_beta_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:08:16.69031+00:00
-- url     : https://prove2.me/submissions/aa8b3425-056f-4fcd-8069-729c0624d648

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
import Theorems.hex_5c.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_sign_Pt
import Theorems.hex_7e.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_rowsR_mem
import Theorems.hex_11.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_det_formula
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_ginvH_mul
import Theorems.hex_57.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_ginvH_wCell_last_mul_mulVec_bvec_eI
import Theorems.hex_ca.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_ginvH_wCell_mul_apply_eq_zero
import Theorems.hex_9e.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_qm_rowsN
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JDBeta
open Formalism.FourierDecayAlt.P.CutMP Matrix
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JDBeta
theorem _root_.solution : JDRBeta := by
  intro k r
  refine ⟨((Equiv.Perm.sign (Pt k r 0) : ℤ) : ℂ), by simp, ?_⟩
  intro E _ _ z z' Y f hz c hc g hg
  have h1 := ginvH_wCell_last_mul_mulVec_bvec_eI hc hg
  have h2 := ginvH_wCell_mul_apply_eq_zero (c := c) z hz hg
  have hinv : (Q.wCell k r (Fin.last r) c * g)⁻¹ = ginvH k r (Q.wCell k r (Fin.last r) c * g) :=
    Matrix.inv_eq_left_inv (ginvH_mul hc hg)
  unfold rhatOp NL
  rw [hinv, Finset.smul_sum]
  have hL : ∀ i : Fin (k + 1), (∑ J ∈ jSetR k r,
      (((-1 : ℂ) ^ (i : ℕ)) * herm (Hpk k r) (bvec (wI k r i)) z' * beJ k r z (Q.wCell k r (Fin.last r) c * g) J) •
        qminorOp (Q.EH k r) (rowsR k r i) J (Q.uC k r 0 Y) f (Q.wCell k r (Fin.last r) c * g)) =
      ∑ t : Fin (k + 1), (((-1 : ℂ) ^ (i : ℕ)) * herm (Hpk k r) (bvec (wI k r i)) z' *
        (((Equiv.Perm.sign (Pt k r t) : ℤ) : ℂ) * (∏ a, star (c a)) *
          (ginvH k r (Q.wCell k r (Fin.last r) c * g) *ᵥ z) (wI k r t))) •
        qminorOp (Q.EH k r) (rowsR k r i) (rowsR k r t) (Q.uC k r 0 Y) f (Q.wCell k r (Fin.last r) c * g) := by
    intro i
    classical
    rw [Finset.sum_congr rfl (fun J hJ => by
      rw [det_formula z _ (fun a => star (c a)) h1 h2 J (by
        simp only [jSetR, Finset.mem_filter] at hJ; convert hJ.2)])]
    simp only [Finset.mul_sum, Finset.sum_smul, mul_ite, mul_zero, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_eq' (jSetR k r) (rowsR k r t), if_pos (rowsR_mem t)]
  rw [Finset.sum_congr rfl fun i _ => hL i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_smul]
  have hs := sign_Pt (k := k) (r := r) t.val t.isLt
  simp only [Fin.eta] at hs
  have hp : (∏ a, star (c a)) = starRingEnd ℂ (∏ a, c a) := by
    rw [map_prod]; rfl
  rw [qm_rowsN]
  congr 1
  rw [hs, hp]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.CutMP.JDBeta
