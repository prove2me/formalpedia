-- Prove2me | solution 1 for GlobalTheory.EvenTheta.transl_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:27:08.629406+00:00
-- url     : https://prove2.me/submissions/e0b0f227-fa4a-4f43-ad2a-bad287683dc3

import Mathlib
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_fd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesSupNormMulPadicComplex
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_b8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOneOfIsogenySeriesIdentitiesStatement
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameterStatement
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_b3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyFibresEvenThetaSigmaStarSquareQuotientStatement
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenThetaStatement
import Definitions.hex_9c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTranslateSqEqSigmaStarStatement
import Definitions.hex_ca.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaDoubleTranslateMulStatement
import Definitions.hex_6c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneEvenNormUnitAtTwoStatement
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_34.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTorsionTranslateIntegralSeriesStatement
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaFunctionsOverTwoUnitAndIntegral
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_EvenTheta_lamC_coe
import Theorems.hex_76.hex_e0.Thm_GlobalTheory_EvenTheta_IntSer_bdd
import Theorems.hex_5a.hex_2c.Thm_GlobalTheory_EvenTheta_IntSer_mul
import Theorems.hex_f8.hex_a9.Thm_GlobalTheory_EvenTheta_IntSer_add
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_EvenTheta_BddSer_mul
import Theorems.hex_2f.hex_e0.Thm_GlobalTheory_EvenTheta_BddSer_add
import Theorems.hex_87.hex_7d.Thm_GlobalTheory_EvenTheta_bdd_C
import Theorems.hex_f2.hex_92.Thm_GlobalTheory_EvenTheta_IntSer_inv
import Theorems.hex_5e.hex_9c.Thm_GlobalTheory_EvenTheta_IntSer_sq
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_EvenTheta_atU_mul
import Theorems.hex_0d.hex_c8.Thm_GlobalTheory_EvenTheta_atU_add
import Theorems.hex_bb.hex_70.Thm_GlobalTheory_EvenTheta_atU_smul
import Theorems.hex_a4.hex_a6.Thm_GlobalTheory_EvenTheta_atU_sq
import Theorems.hex_11.hex_69.Thm_GlobalTheory_EvenTheta_alg_th
import Theorems.hex_dc.hex_15.Thm_GlobalTheory_EvenTheta_atU_th_sq
import Theorems.hex_b9.hex_38.Thm_GlobalTheory_EvenTheta_tors_laQ
import Theorems.hex_bb.hex_43.Thm_GlobalTheory_EvenTheta_tors_two
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_EvenTheta_tors_half
import Theorems.hex_2a.hex_c8.Thm_GlobalTheory_EvenTheta_exists_tau
import Theorems.hex_44.hex_c3.Thm_GlobalTheory_EvenTheta_int_E_sq
import Theorems.hex_42.hex_bc.Thm_GlobalTheory_EvenTheta_transl_sq
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_cb.hex_3e.Thm_Formalism_L2_KerInert_Sigma_lamC_coe
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_c3.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_add
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_8e.hex_ec.Thm_Formalism_L2_Th1_E_ScaledTorsionTransport_transport
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_f0.hex_db.Thm_Formalism_L2_Th1_E_TransW_Sim_sq
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_3c.hex_0b.Thm_Formalism_L2_Th1_F_Universal_IsU_add
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_ad.hex_00.Thm_GlobalTheory_CurveLattice_exists_tau
import Theorems.hex_2d.hex_32.Thm_GlobalTheory_EvenTheta_Isog_IntSer_bdd
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_e2.hex_0f.Thm_GlobalTheory_ModelDouble_lamC_coe
import Theorems.hex_f9.hex_8d.Thm_GlobalTheory_SerTransport_lamC_coe
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_SerTransport_transport
import Theorems.hex_d1.hex_00.Thm_GlobalTheory_T_U1_two_mul_th0_mul_th0_eq
import Theorems.hex_bb.hex_d8.Thm_GlobalTheory_T_algebraicTaylor_torsionTranslate_evenTheta
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_ThetaPar_ModelPoint_lamC_coe
import Theorems.hex_44.hex_21.Thm_GlobalTheory_ThetaPar_tors_two
import Theorems.hex_99.hex_10.Thm_GlobalTheory_ThetaTransl_bdd_C
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add
import Theorems.hex_32.hex_12.Thm_PI_ExpIntWProof_Key_Fx_mul
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_3c.hex_85.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_add
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_b6.hex_41.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_add
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_ef.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_HasT_add
import Theorems.hex_d7.hex_fc.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_add
import Theorems.hex_5b.hex_c6.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_bdd
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.EvenTheta
variable {g : GL3Theta.G1 2} {t₀ : ℂ} (hok : g.Ok) (hlat : IsLat g.abelian₂) (hdisc : TaylorLogMetric.discr g.abelian₂ = 1)
  (h2 : g2 g.abelian₂ ∈ Qbar) (h3 : g3 g.abelian₂ ∈ Qbar)
  (hwp : ∀ t, InRationalLattice g.abelian₂ t → t ∉ g.abelian₂ → wpF g.abelian₂ t ∈ Qbar)
  (halg : ∀ x, InRationalLattice g.abelian₂ x → AlgEnt (U1 g.abelian₂ x (sgStar g.abelian₂)))
  (hnm : t₀ ∉ g.abelian₂) (htwo : 2 * t₀ ∈ g.abelian₂)
variable (htr : ∀ t : ℂ, GL3Theta.Tors1 2 g.abelian₂ t →
      IntegralMv ((ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * g.atU (U1 g.abelian₂ t (sgStar g.abelian₂))) ∧
      ‖PowerSeries.constantCoeff (g.atU (U1 g.abelian₂ t (sgStar g.abelian₂)))‖ = 1)
variable (hf : IntSer (g.atU (GL3Theta.th0 g.abelian₂ t₀))) (hx : ‖xAt g t₀‖ ≤ 1)
include hok hlat hdisc h2 h3 hwp halg hnm htwo htr hf hx
namespace GlobalTheory.EvenTheta
theorem _root_.solution {t : ℂ} (ht : GL3Theta.Tors1 2 g.abelian₂ t) :
    BddSer (g.atU (U1 g.abelian₂ t (GL3Theta.th0 g.abelian₂ t₀))) := by
  obtain ⟨s, ω, hs, hω, e2⟩ := tors_half ht
  obtain ⟨hA, hsh⟩ := GlobalTheory.T.algebraicTaylor_torsionTranslate_evenTheta g.abelian₂ hlat halg t₀ hnm htwo t (tors_laQ ht)
  obtain ⟨κ, hκ, hκ0, hκe⟩ := hsh ω hω
  rw [← e2] at hκe
  have hAs := (GlobalTheory.T.algebraicTaylor_torsionTranslate_evenTheta g.abelian₂ hlat halg t₀ hnm htwo s (tors_laQ hs)).1
  have hA2 := (GlobalTheory.T.algebraicTaylor_torsionTranslate_evenTheta g.abelian₂ hlat halg t₀ hnm htwo _ (tors_laQ (tors_two hs))).1
  have hA0 := alg_th hlat halg hnm htwo
  have hs1 := halg _ (tors_laQ hs)
  obtain ⟨τ, a1, -, a3, a4, a5⟩ := exists_tau hok hlat hdisc h2 h3 halg htr hs
  obtain ⟨H, b1, -, b2⟩ := transl_sq hok hlat hdisc h2 h3 hwp halg hnm htwo htr hx hs
  have hE2 := int_E_sq hok hlat hdisc h2 h3 hwp halg hnm htwo hf hx
  obtain ⟨hf0, -⟩ := atU_th_sq hok hlat h2 h3 hwp halg hnm htwo
  have q1 := ((GlobalTheory.SerTransport.transport 2 g).2.2.1 _ hAs).1
  have q2 := ((GlobalTheory.SerTransport.transport 2 g).2.2.1 _ hA2).1
  have hc0 : U1 g.abelian₂ s (sgStar g.abelian₂) 0 ≠ 0 := by
    intro h
    rw [h, lamC_coe _ (zero_mem _)] at a4
    exact zero_ne_one ((norm_zero.symm.trans (congrArg norm (map_zero g.lam).symm)).trans a4)
  obtain ⟨c₁, c₂, hc1, hc2, hid⟩ : ∃ c₁ c₂ : ℂ, c₁ ∈ Qbar ∧ c₂ ∈ Qbar ∧ (fun z =>
      U1 g.abelian₂ t (GL3Theta.th0 g.abelian₂ t₀) z * GL3Theta.th0 g.abelian₂ t₀ z) = fun z =>
      c₁ * U1 g.abelian₂ s (GL3Theta.th0 g.abelian₂ t₀) z ^ 2 + c₂ * U1 g.abelian₂ s (sgStar g.abelian₂) z ^ 2 := by
    refine ⟨U1 g.abelian₂ s (GL3Theta.th0 g.abelian₂ t₀) 0 ^ 2 / κ, (U1 g.abelian₂ (2 * s) (GL3Theta.th0 g.abelian₂ t₀) 0 -
      U1 g.abelian₂ s (GL3Theta.th0 g.abelian₂ t₀) 0 ^ 4) / (U1 g.abelian₂ s (sgStar g.abelian₂) 0 ^ 2 * κ),
      div_mem (pow_mem q1 _) hκ, div_mem (sub_mem q2 (pow_mem q1 _)) (mul_mem (pow_mem a3 _) hκ),
      funext fun z => ?_⟩
    have := GlobalTheory.T.U1_two_mul_th0_mul_th0_eq g.abelian₂ hlat t₀ hnm htwo s hs.1 z
    rw [hκe z] at this
    field_simp
    linear_combination this
  have e := (atU_mul g hA hA0).2
  have m1 := atU_smul g hc1 (atU_sq g hAs).1
  have m2 := atU_smul g hc2 (atU_sq g hs1).1
  rw [hid, (atU_add g m1.1 m2.1).2, m1.2, m2.2, (atU_sq g hAs).2, (atU_sq g hs1).2, a5, b2, mul_pow] at e
  have hb := (((bdd_C (lamC g.lam c₁)).mul (hE2.mul b1).bdd).add
    ((bdd_C (lamC g.lam c₂)).mul (hE2.mul a1.sq).bdd)).mul (hf.inv (by rw [hf0, norm_one])).bdd
  rwa [e, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hf0]; exact one_ne_zero), mul_one] at hb
end GlobalTheory.EvenTheta
