-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_cc_integral_mul_eq_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:19.081994+00:00
-- url     : https://prove2.me/submissions/4587a106-30ff-4aec-bd93-cd010e980bed

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_detModule_finEmb
import Theorems.hex_75.hex_1e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_retractOne
import Theorems.hex_6f.hex_57.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul_finEmb
import Theorems.hex_71.hex_ee.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retract_infEmb
import Theorems.hex_a2.hex_82.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finPart_retract
import Theorems.hex_6b.hex_e5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_mul_positiveScalar
import Theorems.hex_11.hex_01.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_mul_finiteEmbedding_comm
import Theorems.hex_99.hex_79.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_of_bound_of_compact
import Theorems.hex_98.hex_95.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isCompact_posRealUnitInterval
import Theorems.hex_b9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integral_indicator_kbar
import Theorems.hex_4b.hex_72.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_openSubgroupOf
import Theorems.hex_3d.hex_d7.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isCompact_openSubgroupOf
import Theorems.hex_9d.hex_28.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_F0fun
import Theorems.hex_23.hex_d5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_hasCompactSupport_F0fun
import Theorems.hex_cd.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_F0fun_finOne_mul
import Theorems.hex_ed.hex_80.Thm_GroundTheory_Automorphic_CuspidalSpectrum_F0fun_archP
import Theorems.hex_ef.hex_e6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_infFinEquiv_apply
import Theorems.hex_e6.hex_80.Thm_GroundTheory_Automorphic_CuspidalSpectrum_image_mul_centralSection_eq
import Theorems.hex_fe.hex_78.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_eq_smul_map_retract
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_82.hex_4c.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
import Theorems.hex_0f.hex_e2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
import Theorems.hex_90.hex_b7.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
import Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
    (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (κ : archGroup K n → ℂ) (hκ : Continuous κ) (hκc : HasCompactSupport κ) :
    ∃ (F₀ : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (c : ℝ), 0 < c ∧
      (∀ u ∈ U, ∀ x, F₀ (finOne K n u * x) = F₀ x) ∧
      ∀ Θ : normOneGL K n → ℂ, Continuous Θ → (∀ u ∈ U, ∀ x, Θ (x * finOne K n u) = Θ x) →
        ∫ x, F₀ x * Θ x ∂μ = c * ∫ a, κ a * Θ (archP K n a) ∂ν := by
  set μf : Measure (AdelicGLn.FiniteAdelicGL K n) := Measure.haar with hμf
  set m : Measure (archGroup K n × AdelicGLn.FiniteAdelicGL K n) := ν.prod μf with hmdef
  have hm : m.IsHaarMeasure := by rw [hmdef]; infer_instance
  set μA : Measure (AdelicGLn.AdelicGL K n) := Measure.map (infFinEquiv K n) m with hμAdef
  have hμA : μA.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map m (infFinEquiv K n)
  obtain ⟨c₁, hc₁0, hc₁, hμ⟩ := exists_eq_smul_map_retract hn μ μA
  set U' : Set (AdelicGLn.FiniteAdelicGL K n) :=
    (finOpenSubgroup U hU : Set (AdelicGLn.FiniteAdelicGL K n)) with hU'def
  have hU'o : IsOpen U' := (finOpenSubgroup U hU).isOpen
  have hU'm : MeasurableSet U' := hU'o.measurableSet
  have hU'0 : μf U' ≠ 0 := hU'o.measure_ne_zero μf ⟨1, (finOpenSubgroup U hU).one_mem⟩
  have hU'top : μf U' ≠ ⊤ := (isCompact_openSubgroupOf U hU).measure_lt_top.ne
  set F₀ : CompactlySupportedContinuousMap (normOneGL K n) ℂ :=
    ⟨⟨F0fun U hU κ, continuous_F0fun U hU hn hκ hκc⟩, hasCompactSupport_F0fun U hU hn hκc⟩ with hF₀
  have hF₀apply : ∀ x, F₀ x = F0fun U hU κ x := fun x => rfl
  refine ⟨F₀, c₁.toReal * (μf U').toReal,
    mul_pos (ENNReal.toReal_pos hc₁0 hc₁) (ENNReal.toReal_pos hU'0 hU'top),
    fun u hu x => F0fun_finOne_mul U hU κ hu x, fun Θ hΘ hΘU => ?_⟩
  set I := posRealUnitInterval
  set S := detModule K n ⁻¹' I with hSdef
  have hS : MeasurableSet S := continuous_detModule.measurable measurableSet_posRealUnitInterval
  set Ξ : normOneGL K n → ℂ := fun x => F₀ x * Θ x with hΞdef
  have hΞ : Continuous Ξ := F₀.continuous.mul hΘ
  have hΞc : HasCompactSupport Ξ := F₀.hasCompactSupport.mul_right
  set Fp : archGroup K n × AdelicGLn.FiniteAdelicGL K n → ℂ :=
    fun p => S.indicator (fun g => Ξ (retractOne g)) (infFinEquiv K n p) with hFpdef
  have hFm : Measurable (S.indicator (fun g => Ξ (retractOne g))) :=
    (hΞ.comp continuous_retractOne).measurable.indicator hS

  have hecont : Continuous (infFinEquiv K n) := (infFinEquiv K n).continuous
  have step1 : ∫ x, Ξ x ∂μ = c₁.toReal • ∫ p, Fp p ∂m := by
    rw [hμ, integral_smul_measure, integral_map continuous_retractOne.aemeasurable hΞ.aestronglyMeasurable,
      ← integral_indicator hS, hμAdef, integral_map hecont.aemeasurable hFm.aestronglyMeasurable]

  have hFpint : Integrable Fp m := by
    obtain ⟨M, hM⟩ := hΞ.bounded_above_of_compact_support hΞc
    have hC : IsCompact ((infFinEquiv K n) ⁻¹' (retractOne ⁻¹' tsupport Ξ ∩ S)) := by
      refine (infFinEquiv K n).toHomeomorph.isCompact_preimage.2 ?_
      rw [← image_mul_centralSection_eq hn]
      exact (hΞc.isCompact.prod isCompact_posRealUnitInterval).image
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_centralSection.comp continuous_snd))
    refine integrable_of_bound_of_compact (hFm.comp (infFinEquiv K n).continuous.measurable).aestronglyMeasurable
      hC M (fun p _ => (norm_indicator_le_norm_self _ _).trans (hM _)) fun p hp => ?_
    simp only [hFpdef]
    by_contra hne
    apply hp
    have hpS : infFinEquiv K n p ∈ S := by
      by_contra h0
      exact hne (indicator_of_notMem h0 _)
    rw [indicator_of_mem hpS] at hne
    exact ⟨subset_tsupport _ hne, hpS⟩
  have step2 : ∫ p, Fp p ∂m = ∫ a, ∫ h, Fp (a, h) ∂μf ∂ν := integral_prod Fp hFpint

  have step3 : ∀ a : archGroup K n, ∫ h, Fp (a, h) ∂μf =
      (μf U').toReal • (I.indicator (fun _ => (1 : ℂ)) (detA K n a) * (kbar κ a * Θ (archP K n a))) := by
    intro a
    have hpt : ∀ h, Fp (a, h) =
        U'.indicator (fun _ => I.indicator (fun _ => (1 : ℂ)) (detA K n a) * (kbar κ a * Θ (archP K n a))) h := by
      intro h
      by_cases hh : h ∈ U'
      · rw [indicator_of_mem hh]
        have hh' : h ∈ Subtype.val '' (U : Set (AdelicGLn.integralFiniteGL K n)) := by
          rw [← coe_openSubgroupOf U hU]
          exact hh
        obtain ⟨u, hu, rfl⟩ := hh'
        have hr : retractOne (infFinEquiv K n (a, (u : AdelicGLn.FiniteAdelicGL K n))) =
            archP K n a * finOne K n u := by
          rw [infFinEquiv_apply, retractOne_mul_finEmb _ u.2, retract_infEmb]
        have hd : detModule K n (infFinEquiv K n (a, (u : AdelicGLn.FiniteAdelicGL K n))) = detA K n a := by
          rw [infFinEquiv_apply, map_mul, detModule_finEmb u.2, mul_one]
          rfl
        have hΞv : Ξ (archP K n a * finOne K n u) = kbar κ a * Θ (archP K n a) := by
          simp only [hΞdef, hF₀apply]
          rw [archimedeanProjection_mul_finiteEmbedding_comm, F0fun_finOne_mul U hU κ hu, F0fun_archP, ← archimedeanProjection_mul_finiteEmbedding_comm,
            hΘU u hu]
        have hmemS : infFinEquiv K n (a, (u : AdelicGLn.FiniteAdelicGL K n)) ∈ S ↔ detA K n a ∈ I := by
          rw [hSdef, mem_preimage, hd]
        show S.indicator (fun g => Ξ (retractOne g)) (infFinEquiv K n (a, (u : AdelicGLn.FiniteAdelicGL K n))) = _
        by_cases hI : detA K n a ∈ I
        · rw [indicator_of_mem (hmemS.2 hI), indicator_of_mem hI, hr, hΞv, one_mul]
        · rw [indicator_of_notMem (fun h => hI (hmemS.1 h)), indicator_of_notMem hI, zero_mul]
      · rw [indicator_of_notMem hh]
        simp only [hFpdef]
        by_cases hS' : infFinEquiv K n (a, h) ∈ S
        · rw [indicator_of_mem hS']
          have h0 : F₀ (retractOne (infFinEquiv K n (a, h))) = 0 := by
            rw [hF₀apply]
            unfold F0fun
            refine indicator_of_notMem ?_ _
            simp only [finUSet, mem_ofPred_eq, finPart_retract, infFinEquiv_apply, map_mul, finPart_infEmb,
              finPart_finEmb, one_mul]
            exact hh
          simp only [hΞdef, h0, zero_mul]
        · rw [indicator_of_notMem hS']
    simp_rw [hpt]
    rw [integral_indicator_const _ hU'm, measureReal_def]

  have step4 : ∫ a, I.indicator (fun _ => (1 : ℂ)) (detA K n a) * (kbar κ a * Θ (archP K n a)) ∂ν =
      ∫ a, κ a * Θ (archP K n a) ∂ν :=
    integral_indicator_kbar hn hκ hκc (hΘ.comp continuous_archP)
      (fun a s => by simp only [Function.comp_apply, archimedeanProjection_mul_positiveScalar hn]) ν
  calc ∫ x, F₀ x * Θ x ∂μ = ∫ x, Ξ x ∂μ := rfl
    _ = c₁.toReal • ∫ a, (μf U').toReal •
          (I.indicator (fun _ => (1 : ℂ)) (detA K n a) * (kbar κ a * Θ (archP K n a))) ∂ν := by
        rw [step1, step2]
        congr 1
        exact integral_congr_ae (Eventually.of_forall step3)
    _ = ((c₁.toReal * (μf U').toReal : ℝ) : ℂ) * ∫ a, κ a * Θ (archP K n a) ∂ν := by
        rw [integral_smul, step4, smul_smul, Complex.real_smul]
end GroundTheory.Automorphic.CuspidalSpectrum
