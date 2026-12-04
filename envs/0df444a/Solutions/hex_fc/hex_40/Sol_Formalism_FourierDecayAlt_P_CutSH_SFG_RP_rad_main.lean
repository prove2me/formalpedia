-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.RP.rad_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:06:39.449366+00:00
-- url     : https://prove2.me/submissions/efa7af84-99e1-4a69-bf6c-cd6c97a821db

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
import Theorems.hex_34.hex_1d.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_nq_L
import Theorems.hex_7c.hex_68.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_nq_V
import Theorems.hex_03.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_nq_0
import Theorems.hex_f9.hex_69.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_mn_L
import Theorems.hex_ba.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_mn_V
import Theorems.hex_5f.hex_73.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_mn_0
import Theorems.hex_08.hex_33.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_radial_entry_middle_zero
import Theorems.hex_1c.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_rn_VV
import Theorems.hex_2b.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_radial_entry_lower_zero
import Theorems.hex_ca.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_hpk_le
import Theorems.hex_af.hex_0b.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_hpk_sq
import Theorems.hex_e3.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_vm_bd
import Theorems.hex_72.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_dot_bd
import Theorems.hex_b6.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_div_bd
import Theorems.hex_13.hex_1d.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_norm_Id
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f5.hex_01.Thm_Formalism_FourierDecayAlt_P_PBH_rn_unit
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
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
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_18.hex_40.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_sq
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_77.hex_d4.Thm_P2M_PI_MirrorSection__hpk_sq_11f9368bd9ae
import Theorems.hex_2d.hex_76.Thm_PI_PolynomialProperness_GN_hpk_sq
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_b6.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_hpk_sq
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_00.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_HermitianLiftIdentities_hpk_sq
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


section
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSH.SFG.RP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
variable {k ρ : ℕ}
private theorem wMat_one_eq_one : G.wMat 1 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [G.wMat]
private theorem rn_eB_zero_entries_eq (y : U.RC k 1 ρ) :
    U.Rn k 1 ρ y (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) = 1 ∧
      (∀ v, U.Rn k 1 ρ y (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) (U.eB k 1 ρ (Sum.inl (Sum.inr v))) =
        -Matrix.vecMul (star (cy y)) (Hpk k ρ) v) ∧
      U.Rn k 1 ρ y (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) (U.eB k 1 ρ (Sum.inr 0)) =
        -(1 / 2 : ℂ) * nn y + Complex.I * (dy y : ℂ) := by
  refine ⟨?_, fun v => ?_, ?_⟩ <;>
    simp [U.Rn, U.blk3, wMat_one_eq_one, cy, dy, nn, U.skewOf, G.strictUpper, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply]
end Formalism.FourierDecayAlt.P.CutSH.SFG.RP
namespace Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.CutSH.SFG.RP
end Formalism.FourierDecayAlt.P.CutSH.SFG
end
end

set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG Formalism.FourierDecayAlt.P.CutSH.SFG.RP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
variable {k ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.CutSH.SFG.RP
theorem _root_.solution (t : ℂ) (γ : B.Mat k ρ) (x x' : U.RC k 1 ρ) {R δ : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R)
    (ht : δ ≤ ‖t‖)
    (hQ : ∀ p q, ‖((U.Rn k 1 ρ x)⁻¹ * U.mMap k 1 ρ (Matrix.of fun _ _ => t) γ * U.Rn k 1 ρ x') p q‖ ≤ R) :
    (∀ v, ‖cy x v‖ ≤ R / δ) ∧
      |dy x| ≤ R / δ + ((2 * ρ + k + 1 : ℕ) : ℝ) * ((((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ)) * (R / δ)) / 2 ∧
      (∀ v, ‖cy x' v‖ ≤ ((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ)) ∧
      |dy x'| ≤ R / δ + ((2 * ρ + k + 1 : ℕ) : ℝ) * ((R / δ) * (((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ))) / 2 ∧
      ∀ i j, ‖γ i j‖ ≤ R + R / δ * R := by
  have hRd : 0 ≤ R / δ := div_nonneg hR0 hδ.le
  have hnR : 0 ≤ ((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ) := mul_nonneg (Nat.cast_nonneg _) hRd
  set P := (U.Rn k 1 ρ x)⁻¹ * U.mMap k 1 ρ (Matrix.of fun _ _ => t) γ * U.Rn k 1 ρ x' with hPdef
  have key : U.Rn k 1 ρ x * P = U.mMap k 1 ρ (Matrix.of fun _ _ => t) γ * U.Rn k 1 ρ x' := by
    rw [hPdef, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ (rn_unit x), one_mul]
  have eL : ∀ q, P (U.eB k 1 ρ (Sum.inr 0)) q = t * U.Rn k 1 ρ x' (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) q := by
    intro q
    have h := congrFun (congrFun key (U.eB k 1 ρ (Sum.inr 0))) q
    rw [nq_L, mn_L] at h
    simpa using h
  have eV : ∀ w q, P (U.eB k 1 ρ (Sum.inl (Sum.inr w))) q + cy x w * P (U.eB k 1 ρ (Sum.inr 0)) q =
      ∑ v, γ w v * U.Rn k 1 ρ x' (U.eB k 1 ρ (Sum.inl (Sum.inr v))) q := by
    intro w q
    have h := congrFun (congrFun key (U.eB k 1 ρ (Sum.inl (Sum.inr w)))) q
    rw [nq_V, mn_V] at h
    exact h
  have eO := congrFun (congrFun key (U.eB k 1 ρ (Sum.inl (Sum.inl 0)))) (U.eB k 1 ρ (Sum.inl (Sum.inl 0)))
  rw [nq_0, mn_0, radial_entry_lower_zero, mul_zero] at eO
  obtain ⟨hOO, hOV, hOL⟩ := rn_eB_zero_entries_eq x'
  have PLO : P (U.eB k 1 ρ (Sum.inr 0)) (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) = t := by
    rw [eL, hOO, mul_one]
  have PVO : ∀ w, P (U.eB k 1 ρ (Sum.inl (Sum.inr w))) (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) = -(cy x w * t) := by
    intro w
    have h := eV w (U.eB k 1 ρ (Sum.inl (Sum.inl 0)))
    rw [PLO, Finset.sum_eq_zero (fun v _ => by rw [radial_entry_middle_zero, mul_zero])] at h
    linear_combination h
  have hcx : ∀ v, ‖cy x v‖ ≤ R / δ := fun v =>
    div_bd hδ ht (by rw [← norm_neg, ← PVO]; exact hQ _ _)
  have hux : ∀ v, ‖Matrix.vecMul (star (cy x)) (Hpk k ρ) v‖ ≤ ((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ) :=
    vm_bd _ _ hpk_le hRd (fun i => by rw [Pi.star_apply, norm_star]; exact hcx i)
  have hnn : ‖nn x‖ ≤ ((2 * ρ + k + 1 : ℕ) : ℝ) * ((((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ)) * (R / δ)) :=
    dot_bd _ _ hnR hRd hux hcx
  rw [PLO] at eO
  simp only [PVO] at eO
  have hsum : ∑ v, -Matrix.vecMul (star (cy x)) (Hpk k ρ) v * -(cy x v * t) = nn x * t := by
    unfold nn dotProduct
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum] at eO
  have ha : ‖(1 / 2 : ℂ) * nn x + Complex.I * (dy x : ℂ)‖ ≤ R / δ := by
    refine div_bd hδ ht ?_
    have h : ((1 / 2 : ℂ) * nn x + Complex.I * (dy x : ℂ)) * t =
        -P (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) := by
      linear_combination eO
    rw [h, norm_neg]
    exact hQ _ _
  have PLV : ∀ v, P (U.eB k 1 ρ (Sum.inr 0)) (U.eB k 1 ρ (Sum.inl (Sum.inr v))) =
      t * -Matrix.vecMul (star (cy x')) (Hpk k ρ) v := by
    intro v
    rw [eL, hOV]
  have hu' : ∀ v, ‖Matrix.vecMul (star (cy x')) (Hpk k ρ) v‖ ≤ R / δ := by
    intro v
    refine div_bd hδ ht ?_
    calc ‖Matrix.vecMul (star (cy x')) (Hpk k ρ) v * t‖
        = ‖P (U.eB k 1 ρ (Sum.inr 0)) (U.eB k 1 ρ (Sum.inl (Sum.inr v)))‖ := by
          rw [PLV, norm_mul, norm_mul, norm_neg, mul_comm]
      _ ≤ R := hQ _ _
  have hs : Matrix.vecMul (Matrix.vecMul (star (cy x')) (Hpk k ρ)) (Hpk k ρ) = star (cy x') := by
    rw [Matrix.vecMul_vecMul, hpk_sq, Matrix.vecMul_one]
  have hcx' : ∀ v, ‖cy x' v‖ ≤ ((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ) := by
    intro v
    rw [← norm_star, ← Pi.star_apply, ← hs]
    exact vm_bd _ _ hpk_le hRd hu' v
  have hnn' : ‖nn x'‖ ≤ ((2 * ρ + k + 1 : ℕ) : ℝ) * ((R / δ) * (((2 * ρ + k + 1 : ℕ) : ℝ) * (R / δ))) :=
    dot_bd _ _ hRd hnR hu' hcx'
  have ha' : ‖-(1 / 2 : ℂ) * nn x' + Complex.I * (dy x' : ℂ)‖ ≤ R / δ := by
    refine div_bd hδ ht ?_
    rw [mul_comm, ← hOL, ← eL]
    exact hQ _ _
  have hhalf : ∀ z : ℂ, ‖(1 / 2 : ℂ) * z‖ = ‖z‖ / 2 := by
    intro z
    rw [norm_mul]
    norm_num
    ring
  refine ⟨hcx, ?_, hcx', ?_, ?_⟩
  · calc |dy x| = ‖Complex.I * (dy x : ℂ)‖ := (norm_Id _).symm
      _ = ‖((1 / 2 : ℂ) * nn x + Complex.I * (dy x : ℂ)) - (1 / 2 : ℂ) * nn x‖ := by ring_nf
      _ ≤ ‖(1 / 2 : ℂ) * nn x + Complex.I * (dy x : ℂ)‖ + ‖(1 / 2 : ℂ) * nn x‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [hhalf]
        linarith
  · calc |dy x'| = ‖Complex.I * (dy x' : ℂ)‖ := (norm_Id _).symm
      _ = ‖(-(1 / 2 : ℂ) * nn x' + Complex.I * (dy x' : ℂ)) + (1 / 2 : ℂ) * nn x'‖ := by ring_nf
      _ ≤ ‖-(1 / 2 : ℂ) * nn x' + Complex.I * (dy x' : ℂ)‖ + ‖(1 / 2 : ℂ) * nn x'‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [hhalf]
        linarith
  · intro i j
    have h := eV i (U.eB k 1 ρ (Sum.inl (Sum.inr j)))
    simp only [rn_VV, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [← h]
    calc _ ≤ ‖P (U.eB k 1 ρ (Sum.inl (Sum.inr i))) (U.eB k 1 ρ (Sum.inl (Sum.inr j)))‖ +
          ‖cy x i * P (U.eB k 1 ρ (Sum.inr 0)) (U.eB k 1 ρ (Sum.inl (Sum.inr j)))‖ := norm_add_le _ _
      _ ≤ R + R / δ * R := by
        rw [norm_mul]
        gcongr
        · exact hQ _ _
        · exact hcx i
        · exact hQ _ _
end Formalism.FourierDecayAlt.P.CutSH.SFG.RP
