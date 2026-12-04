-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.group_equations_post_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:47:02.700669+00:00
-- url     : https://prove2.me/submissions/9d1cb039-7291-40c5-807f-926546ec204b

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_9c.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupEquationsPostHolds
import Theorems.hex_6a.hex_80.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_rdV
import Theorems.hex_ad.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_ldV
import Theorems.hex_05.hex_34.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_fderiv_post
import Theorems.hex_20.hex_6c.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_capR_post
import Theorems.hex_b2.hex_f0.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_capLft_post
import Theorems.hex_9b.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_glev0
import Theorems.hex_f3.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_rd_loc
import Theorems.hex_d4.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_ld_loc
import Theorems.hex_ef.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gp_glob
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_5b.hex_fe.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_good_capR
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_a7.hex_34.Thm_Formalism_FourierDecayAlt_P_JFxB_cvPost
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_a4.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx2_good_qminor
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_e8.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx8_loc_capLft
import Theorems.hex_d6.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x2_coe_phi
import Theorems.hex_05.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding
import Theorems.hex_a1.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding_mul
import Theorems.hex_0c.hex_25.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_map
import Theorems.hex_a7.hex_ba.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_mul_levi_embedding
import Theorems.hex_f4.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding
import Theorems.hex_cf.hex_3f.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding_mul
import Theorems.hex_57.hex_92.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_map
import Theorems.hex_69.hex_5c.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_mul_levi_embedding
import Theorems.hex_ce.hex_ff.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding
import Theorems.hex_16.hex_fb.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding_mul
import Theorems.hex_35.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_map
import Theorems.hex_88.hex_3e.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_mul_levi_embedding
import Theorems.hex_32.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding
import Theorems.hex_25.hex_9d.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding_mul
import Theorems.hex_14.hex_77.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_map
import Theorems.hex_1f.hex_f2.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_mul_levi_embedding
import Theorems.hex_fa.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding_mul
import Theorems.hex_b9.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_map
import Theorems.hex_c1.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_mul_levi_embedding
import Theorems.hex_59.hex_24.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding
import Theorems.hex_b4.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_map
import Theorems.hex_26.hex_71.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_mul_levi_embedding
import Theorems.hex_7a.hex_5d.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding_mul
import Theorems.hex_75.hex_e4.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_map
import Theorems.hex_f7.hex_12.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_mul_levi_embedding
import Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding
import Theorems.hex_f4.hex_80.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding_mul
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_map
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_mul_levi_embedding
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding
import Theorems.hex_f4.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding_mul
import Theorems.hex_0f.hex_d6.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_map
import Theorems.hex_93.hex_2c.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_mul_levi_embedding
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x2.coe_phi
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : GEqsPost := by
  intro k r z z' E _ _ J ℓ hG
  obtain ⟨hC, hR1, hL1, hCl, hCr, hCV⟩ := hG
  have loc : ∀ g ∈ JF.Om k r z z', ∃ (V : Set (B.Mat k r)) (J' : B.Mat k r → E), IsOpen V ∧ g ∈ V ∧
      ContDiff ℝ ((2 * r + k + 1 : ℕ) : WithTop ℕ∞) J' ∧ ∀ x ∈ V, x ∈ Q.Glev k r 0 → J x = J' x := by
    intro g hg
    obtain ⟨U, F, hU, hgU, hF, hJF⟩ := hC g ⟨gp_glev0 hg.1, hg.2⟩
    exact gp_glob hU hgU hF hJF
  have hd : ∀ (J' : B.Mat k r → E), ContDiff ℝ ((2 * r + k + 1 : ℕ) : WithTop ℕ∞) J' → ∀ g,
      DifferentiableAt ℝ J' g := fun J' h g => h.differentiable (by simp) g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g₀ hg₀
    obtain ⟨U, F, hU, hgU, hF, hJF⟩ := hC g₀ hg₀
    exact ⟨U, fun x => ℓ (F x), hU, hgU, (ℓ.restrictScalars ℝ).contDiff.comp_contDiffOn hF,
      fun x hx hxG => by simp [hJF x hx hxG]⟩
  · intro X hX
    obtain ⟨c, hc⟩ := hR1 X hX
    refine ⟨c, fun g hg => ?_⟩
    obtain ⟨V, J', hV, hgV, hJ', hJJ'⟩ := loc g hg
    have hdl : DifferentiableAt ℝ (fun x => ℓ (J' x)) g :=
      (ℓ.restrictScalars ℝ).differentiableAt.comp g (hd J' hJ' g)
    rw [gp_rd_loc (f₂ := fun x => ℓ (J' x)) hV (fun x hx hxG => by simp [hJJ' x hx (gp_glev0 hxG)]) hX hg.1 hgV,
      gp_rdV X g _ hdl, gp_fderiv_post ℓ J' g (hd J' hJ' g), ← gp_rdV X g J' (hd J' hJ' g),
      ← gp_rd_loc hV (fun x hx hxG => hJJ' x hx (gp_glev0 hxG)) hX hg.1 hgV, hc g hg, map_smul]
  · intro X hX
    obtain ⟨c, hc⟩ := hL1 X hX
    refine ⟨c, fun g hg => ?_⟩
    obtain ⟨V, J', hV, hgV, hJ', hJJ'⟩ := loc g hg
    have hdl : DifferentiableAt ℝ (fun x => ℓ (J' x)) g :=
      (ℓ.restrictScalars ℝ).differentiableAt.comp g (hd J' hJ' g)
    rw [gp_ld_loc (f₂ := fun x => ℓ (J' x)) hV (fun x hx hxG => by simp [hJJ' x hx (gp_glev0 hxG)]) hX hg.1 hgV,
      gp_ldV X g _ hdl, gp_fderiv_post ℓ J' g (hd J' hJ' g), ← gp_ldV X g J' (hd J' hJ' g),
      ← gp_ld_loc hV (fun x hx hxG => hJJ' x hx (gp_glev0 hxG)) hX hg.1 hgV, hc g hg, map_smul]
  · intro Bs hBs w
    obtain ⟨c, hc⟩ := hCl Bs hBs w
    refine ⟨c, fun g hg => ?_⟩
    obtain ⟨V, J', hV, hgV, hJ', hJJ'⟩ := loc g hg
    have hgx : g ∈ Q.Glev k r 0 ∩ V := ⟨gp_glev0 hg.1, hgV⟩
    have l1 := Qx8.loc_capLft (E := ℂ) (i := 0) hV Bs hBs.1 w (fun x => ℓ (J x)) (fun x => ℓ (J' x))
      (fun x hx => by simp [hJJ' x hx.2 hx.1]) g hgx
    have l2 := Qx8.loc_capLft (E := E) (i := 0) hV Bs hBs.1 w J J' (fun x hx => hJJ' x hx.2 hx.1) g hgx
    have hp := congrFun (gp_capLft_post ℓ Bs w J' (hJ'.of_le (by norm_cast; omega))) g
    rw [l1, ← hp, ← l2, hc g hg, map_smul]
  · intro Bs hBs w
    obtain ⟨c, hc⟩ := hCr Bs hBs w
    refine ⟨c, fun g hg => ?_⟩
    obtain ⟨V, J', hV, hgV, hJ', hJJ'⟩ := loc g hg
    have hgx : g ∈ Q.Glev k r 0 ∩ V := ⟨gp_glev0 hg.1, hgV⟩
    have l1 := (CapelliCoordinates.good_capR (E := ℂ) (i := 0) hV Bs hBs.1 w).loc (fun x => ℓ (J x)) (fun x => ℓ (J' x))
      (fun x hx => by simp [hJJ' x hx.2 hx.1]) g hgx
    have l2 := (CapelliCoordinates.good_capR (E := E) (i := 0) hV Bs hBs.1 w).loc J J' (fun x hx => hJJ' x hx.2 hx.1) g hgx
    have hp := congrFun (gp_capR_post ℓ Bs w J' (hJ'.of_le (by norm_cast; omega))) g
    rw [l1, ← hp, ← l2, hc g hg, map_smul]
  · intro Y
    obtain ⟨c, hc⟩ := hCV Y
    refine ⟨c, fun g hg => ?_⟩
    obtain ⟨V, J', hV, hgV, hJ', hJJ'⟩ := loc g hg
    have hgx : g ∈ Q.Glev k r 0 ∩ V := ⟨gp_glev0 hg.1, hgV⟩
    have l1 : Q.CV k r (Y : ℂ) (fun x => ℓ (J x)) g = Q.CV k r (Y : ℂ) (fun x => ℓ (J' x)) g :=
      (Qx2.good_qminor (E := ℂ) (i := 0) hV id id (Q.uC k r 0 (Y : ℂ))).loc (fun x => ℓ (J x))
        (fun x => ℓ (J' x)) (fun x hx => by simp [hJJ' x hx.2 hx.1]) g hgx
    have l2 : Q.CV k r (Y : ℂ) J g = Q.CV k r (Y : ℂ) J' g :=
      (Qx2.good_qminor (E := E) (i := 0) hV id id (Q.uC k r 0 (Y : ℂ))).loc J J'
        (fun x hx => hJJ' x hx.2 hx.1) g hgx
    have hck : B.CkOn ((2 * r + k + 1 : ℕ) : ℕ∞) (B.GV k r) J' :=
      fun _ _ => ⟨Set.univ, J', isOpen_univ, trivial, by exact_mod_cast hJ'.contDiffOn, fun _ _ _ => rfl⟩
    rw [l1, JFxB.cvPost k r E ℂ (Y : ℂ) ℓ J' hck g hg.1, ← l2, hc g hg, map_smul]
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
