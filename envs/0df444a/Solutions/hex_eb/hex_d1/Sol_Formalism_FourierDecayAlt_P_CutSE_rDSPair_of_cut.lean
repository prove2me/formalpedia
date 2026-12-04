-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rDSPair_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:07:01.076375+00:00
-- url     : https://prove2.me/submissions/78958b35-ccab-4c94-8b82-367599da0028

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
import Theorems.hex_55.hex_02.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsp_ip_congr
import Theorems.hex_41.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsp_resG_congr
import Theorems.hex_cb.hex_58.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsp_resG_ne
import Theorems.hex_70.hex_49.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsp_resG_zero
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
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
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_d4.hex_02.Thm_Formalism_FourierDecayAlt_P_CompactSupportClassLemmas_compact_support_in_class_general
import Theorems.hex_6f.hex_98.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_beta_identity
import Theorems.hex_01.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_residue_formula
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_7d.hex_15.Thm_Formalism_FourierDecayAlt_P_JFxG_cptInCC_G
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_f9.hex_d5.Thm_Formalism_FourierDecayAlt_P_PositiveOrbitOpen_omPlus_open
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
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
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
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
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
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
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hSw : RDSPIpSwap) (hE : RDSPEOm) (hZ : RDSPZeroR) (hX : RDSPExh) (hM : RDSPJFMem)
    (hO : RDSPOp) (hL : RDSPLoc) : RDSPair := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Θ hΘ J K hJ hK Φ₁ Φ₂ Φ₃ Φ₄ h1 h2 h3 h4
    hT
  subst hz hz' hπ hπ'
  obtain ⟨Kc, hKc, hKcD, hKc0⟩ := hT
  obtain ⟨hEO, hEc, hOP⟩ := hE P.k P.r Wp Wq D
  have hC0c : IsCompact (eR P.k P.r '' Kc) := hKc.image_of_continuousOn (hEc.mono hKcD)
  have hC0O : eR P.k P.r '' Kc ⊆ JF.Om P.k P.r D.z D.z' := by
    rintro _ ⟨x, hx, rfl⟩; exact hEO x (hKcD hx)
  obtain ⟨F₁, U₁, hF₁s, hF₁c, hF₁O, -, hC0U₁, -, hF₁K⟩ := hX P.k P.r Wp Wq D K hK _ hC0c hC0O
  obtain ⟨F₂, U₂, hF₂s, hF₂c, hF₂O, hU₂o, hCU₂, hU₂sat, hF₂J⟩ :=
    hX P.k P.r Wp Wq D J hJ _ (hC0c.union hF₁c) (Set.union_subset hC0O hF₁O)
  obtain ⟨⟨hA1s, hA1c, hA1t⟩, -, hJ1⟩ := hO P.k P.r Wp Wq D Θ hΘ.1 hΘ.2.1 F₁ hF₁s hF₁c hF₁O
  obtain ⟨-, ⟨hB2s, hB2c, hB2t⟩, hJ2⟩ := hO P.k P.r Wp Wq D Θ hΘ.1 hΘ.2.1 F₂ hF₂s hF₂c hF₂O
  have hF₁O' : tsupport (B.opApply Θ F₁) ⊆ JF.Om P.k P.r D.z D.z' := hA1t.trans hF₁O
  have hF₂O' : tsupport (B.opAdj Θ F₂) ⊆ JF.Om P.k P.r D.z D.z' := hB2t.trans hF₂O
  have hM1 := hM P.k P.r Wp Wq D F₁ hF₁s hF₁c hF₁O
  have hM2 := hM P.k P.r Wp Wq D F₂ hF₂s hF₂c hF₂O
  have hM3 := hM P.k P.r Wp Wq D _ hA1s hA1c hF₁O'
  have hM4 := hM P.k P.r Wp Wq D _ hB2s hB2c hF₂O'

  have hKeq : ∀ g ∈ JF.Om P.k P.r D.z D.z', K g = B.JF D F₁ g := by
    refine hZ P.k P.r Wp Wq D K (B.JF D F₁) hK hM1.1 fun x hx => ?_
    by_cases hxK : x ∈ Kc
    · exact ((hF₁K (eR P.k P.r x) (hEO x hx)).1 (hC0U₁ ⟨x, hxK, rfl⟩)).symm
    · have h0 : K (eR P.k P.r x) = 0 := by
        refine rdsp_resG_zero K x hx.1 ?_
        rw [← h2 x hx]; exact hKc0 x hxK
      rw [h0, (hF₁K (eR P.k P.r x) (hEO x hx)).2 h0]
  have hOpen : IsOpen (Q.OmPlus P.k P.r D.z D.z') := Formalism.FourierDecayAlt.P.PositiveOrbitOpen.omPlus_open D.z D.z'

  have hΘK : ∀ g ∈ JF.Om P.k P.r D.z D.z', B.opApply Θ K g = B.JF D (B.opApply Θ F₁) g := by
    intro g hg
    rw [(hL P.k P.r Wp Wq Θ _ K (B.JF D F₁) hOpen (fun g' hg' hgv => hKeq g' ⟨hgv, hg'⟩) g hg.2 hg.1).1]
    exact (hJ1 g hg).1

  have hΘJ : ∀ g ∈ JF.Om P.k P.r D.z D.z', g ∈ U₂ → B.opAdj Θ J g = B.JF D (B.opAdj Θ F₂) g := by
    intro g hg hgU
    rw [(hL P.k P.r Wp Wq Θ _ J (B.JF D F₂) (hU₂o.inter hOpen)
      (fun g' hg' hgv => ((hF₂J g' ⟨hgv, hg'.2⟩).1 hg'.1).symm) g ⟨hgU, hg.2⟩ hg.1).2]
    exact (hJ2 g hg).2

  obtain ⟨A₁, hA₁⟩ := radial_residue_formula Wp Wq P D.z D.z' D.π D.π' X μ L st l0 hD _ hM4.1
  obtain ⟨A₂, hA₂⟩ := radial_residue_formula Wp Wq P D.z D.z' D.π D.π' X μ L st l0 hD _ hM1.1
  obtain ⟨A₃, hA₃⟩ := radial_residue_formula Wp Wq P D.z D.z' D.π D.π' X μ L st l0 hD _ hM2.1
  obtain ⟨A₄, hA₄⟩ := radial_residue_formula Wp Wq P D.z D.z' D.π D.π' X μ L st l0 hD _ hM3.1

  have eL : radIp μ Φ₁ Φ₂ = radIp μ A₁ A₂ := by
    unfold radIp
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    by_cases hx : (c, Matrix.of g) ∈ DomR P.k P.r D.z D.z'
    · have e2 : (Φ₂ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) = (A₂ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) := by
        rw [h2 _ hx, hA₂ _ hx]
        exact rdsp_resG_congr _ _ _ (hKeq _ (hEO _ hx))
      refine rdsp_ip_congr e2 fun hne => ?_
      have hxK : (c, Matrix.of g) ∈ Kc := by
        by_contra hxK; exact hne (hKc0 _ hxK)
      rw [h1 _ hx, hA₁ _ hx]
      exact rdsp_resG_congr _ _ _ (hΘJ _ (hEO _ hx) (hCU₂ (Or.inl ⟨_, hxK, rfl⟩)))
    · have z2 : (Φ₂ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) = 0 := Φ₂.2.1 (c, Matrix.of g) hx
      have z2' : (A₂ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) = 0 := A₂.2.1 (c, Matrix.of g) hx
      exact rdsp_ip_congr (z2.trans z2'.symm) fun hne => absurd z2 hne

  have eR' : radIp μ Φ₃ Φ₄ = radIp μ A₃ A₄ := by
    unfold radIp
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    by_cases hx : (c, Matrix.of g) ∈ DomR P.k P.r D.z D.z'
    · have e4 : (Φ₄ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) = (A₄ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) := by
        rw [h4 _ hx, hA₄ _ hx]
        exact rdsp_resG_congr _ _ _ (hΘK _ (hEO _ hx))
      refine rdsp_ip_congr e4 fun hne => ?_
      rw [e4, hA₄ _ hx] at hne
      have hne' := rdsp_resG_ne _ _ hne
      obtain ⟨p, hp, hps⟩ := hM3.2 _ (hEO _ hx) hne'
      have hU : eR P.k P.r (c, Matrix.of g) ∈ U₂ := hU₂sat p hp _ (hEO _ hx) (hCU₂ (Or.inr (hA1t hps)))
      rw [h3 _ hx, hA₃ _ hx]
      exact rdsp_resG_congr _ _ _ ((hF₂J _ (hEO _ hx)).1 hU).symm
    · have z4 : (Φ₄ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) = 0 := Φ₄.2.1 (c, Matrix.of g) hx
      have z4' : (A₄ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of g) = 0 := A₄.2.1 (c, Matrix.of g) hx
      exact rdsp_ip_congr (z4.trans z4'.symm) fun hne => absurd z4 hne

  obtain ⟨C1, -, hB⟩ := radial_beta_identity P.k P.r Wp Wq D μ hD.2.1
  have hcc : ∀ (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV P.k P.r) F → HasCompactSupport F →
      ∀ (A : ℝ) (m : ℕ), B.InCC A m F := fun F hF hFc A m =>
    Formalism.FourierDecayAlt.P.JFxG.cptInCC_G hF hFc (fun g _ hg => image_eq_zero_of_notMem_tsupport hg) A m
  have hβ := Formalism.FourierDecayAlt.P.CompactSupportClassLemmas.compact_support_in_class_general D Θ hΘ.1 hΘ.2.1 F₁ F₂ hF₁s hF₁c (fun g hg _ => hOP (hF₁O hg)) hF₂s hF₂c
    (fun g hg _ => hOP (hF₂O hg))
  rw [eL, eR', hSw P.k P.r D.z D.z' Wp Wq D.π D.π' μ A₁ A₂ 0, hSw P.k P.r D.z D.z' Wp Wq D.π D.π' μ A₃ A₄ 0,
    hB F₁ (B.opAdj Θ F₂) A₂ A₁ (hcc _ hF₁s hF₁c) (hcc _ hB2s hB2c) hA₂ hA₁ 0,
    hB (B.opApply Θ F₁) F₂ A₄ A₃ (hcc _ hA1s hA1c) (hcc _ hF₂s hF₂c) hA₄ hA₃ 0, hβ.2.2.2.2]
end Formalism.FourierDecayAlt.P.CutSE
