-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.covariantRepZero_of_lemmaV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:25:56.931091+00:00
-- url     : https://prove2.me/submissions/12a15e78-eca4-4c33-9411-205d7d837607

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_bf.hex_f8.Thm_Formalism_L2_SG_FixedDecomposition_rHaarRel0_holds
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_82.hex_53.Thm_Formalism_L2_SG_CovariantRepresentation_basis_mem_fixedSubspace
import Theorems.hex_d6.hex_b6.Thm_Formalism_L2_SG_CovariantRepresentation_comp_rk1
import Theorems.hex_a4.hex_2c.Thm_Formalism_L2_SG_CovariantRepresentation_fixNormC
import Theorems.hex_9b.hex_fb.Thm_Formalism_L2_SG_CovariantRepresentation_fix_rv
import Theorems.hex_bc.hex_6c.Thm_Formalism_L2_SG_CovariantRepresentation_ge_mem_fixedSubspace
import Theorems.hex_d0.hex_73.Thm_Formalism_L2_SG_CovariantRepresentation_gz_mem_fixedSubspace
import Theorems.hex_8c.hex_9b.Thm_Formalism_L2_SG_CovariantRepresentation_inS_of_fix
import Theorems.hex_1b.hex_ae.Thm_Formalism_L2_SG_CovariantRepresentation_psiInfU_fix
import Theorems.hex_79.hex_b3.Thm_Formalism_L2_SG_CovariantRepresentation_psiInfU_one
import Theorems.hex_dc.hex_be.Thm_Formalism_L2_SG_CovariantRepresentation_rankOne_map_left_eq_comp
import Theorems.hex_1c.hex_95.Thm_Formalism_L2_SG_CovariantRepresentation_shiftCore
import Theorems.hex_dd.hex_32.Thm_Formalism_L2_SG_CovariantRepresentation_zu_mem_fixedSubspaceOfRepresentative
import Theorems.hex_3c.hex_20.Thm_Formalism_L2_SG_TermOp_Vanish_ROsub_countable
import Theorems.hex_ce.hex_bc.Thm_Formalism_L2_SG_TermOp_Vanish_psiInfU_cont
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_TermOp_Vanish_psiInfU_norm
import Theorems.hex_2f.hex_3e.Thm_Formalism_L2_SG_TermOp_Vanish_rankOneInnerOperator_smul_smul
import Theorems.hex_d9.hex_f8.Thm_Formalism_L2_SG_TermOp_Vanish_setIntegral_image_mul
import Theorems.hex_08.hex_1a.Thm_Formalism_L2_SG_TermOp_Vanish_wu_N
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_31.hex_78.Thm_P2M_Formalism_L2_SG_CovariantRepresentation_fix__rv_c71fd4c87784
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ComplexConjugate
open Formalism.L2.SG.CovariantRepresentation Formalism.L2.SG.HaarPushforward Formalism.L2.SG.HaarRelevantTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution (hA : AvgCore) (hU : GinfUnimod) (hN : NLamNinf) (hC : ChiTrivialC) (hG : PsiInfChar)
    (h1 : RClosedC) (h2 : RODiscreteC) (h3 : RCocompactC) :
    CovariantRepresentationZero := by
  have hRH := rHaarRel0_holds hN hG h1 h2 h3
  have hS : ShiftCore := shiftCore
  have hFN : FixNormC := fixNormC
  intro D X Y u u' t hr hGt Ω hΩ hI h hh
  have := FiniteDimensional.complete ℂ (X.Vpi u)
  have := FiniteDimensional.complete ℂ (X.Vpi u')
  have := hU X.B.I
  have hfe : ∀ v a, uMat (h v) *ᵥ rv X.B.I v (X.eR a) = rv X.B.I v (X.eR a) :=
    fun v a => fix_rv hh (basis_mem_fixedSubspace t.rep a) v
  have hfz : ∀ v, uMat (h v) *ᵥ rv X.B.I v (X.zR u) = rv X.B.I v (X.zR u) :=
    fun v => fix_rv hh (zu_mem_fixedSubspaceOfRepresentative t.rep) v
  have hfe' : ∀ v a, uMat ((t.pt.1⁻¹ * h * t.pt.1) v) *ᵥ rv X.B.I v (X.eR a) = rv X.B.I v (X.eR a) :=
    fun v a => fix'_rv hh (ge_mem_fixedSubspace t.rep a) v
  have hfz' : ∀ v, uMat ((t.pt.1⁻¹ * h * t.pt.1) v) *ᵥ rv X.B.I v (X.zR u') = rv X.B.I v (X.zR u') :=
    fun v => fix'_rv hh (gz_mem_fixedSubspace t.rep) v
  have hS1 : h ∈ X.SinfU u := fun v => inS_of_fix _ _ _ (hfe v) (hfz v)
  have hS2 : t.pt.1⁻¹ * h * t.pt.1 ∈ X.SinfU u' := fun v => inS_of_fix _ _ _ (hfe' v) (hfz' v)
  have hp1 : X.psiInfU u h = 1 := (psiInfU_fix X u h hfe hfz).trans (psiInfU_one X u)
  have hp2 : X.psiInfU u' (t.pt.1⁻¹ * h * t.pt.1) = 1 :=
    (psiInfU_fix X u' _ hfe' hfz').trans (psiInfU_one X u')
  have hWh : ∀ x, X.Wu u (h * x) = X.piU u h (X.Wu u x) := fun x => by
    have e : X.Wu u (h * x) = X.psiInfU u h • X.piU u h (X.Wu u x) := (X.Wu_spec u).1 h hS1 x
    rw [e, hp1, one_smul]
  have hWh' : ∀ y, X.Wu u' ((t.pt.1⁻¹ * h * t.pt.1) * y) = X.piU u' (t.pt.1⁻¹ * h * t.pt.1) (X.Wu u' y) :=
    fun y => by
      have e : X.Wu u' ((t.pt.1⁻¹ * h * t.pt.1) * y) =
          X.psiInfU u' (t.pt.1⁻¹ * h * t.pt.1) • X.piU u' (t.pt.1⁻¹ * h * t.pt.1) (X.Wu u' y) :=
        (X.Wu_spec u').1 _ hS2 y
      rw [e, hp2, one_smul]
  have hΓR : ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin ≤ Rsub hG t := by
    intro s hs
    have hs0 : s ∈ ROset X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin := hs
    obtain ⟨z, n, hz, hzs, hn, hn'⟩ := hs0
    have hl : RatLink X (t.pt⁻¹ * z * t.pt) (t.lin⁻¹ * n * t.lin) :=
      ratLink_mul X (ratLink_mul X (ratLink_inv X t.rep.2.1) hz) t.rep.2.1
    have hs2 := hN D X u' t.lam' _ _ hl hn'
    rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, ← hzs] at hs2
    exact ⟨hzs ▸ hN D X u t.lam z n hz hn, hs2⟩
  by_cases hχ : ∃ r ∈ Rset t, X.psiInfU u r * starRingEnd ℂ (X.psiInfU u' (t.pt.1⁻¹ * r * t.pt.1)) ≠ 1
  ·
    have hOO : OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ω (X.Wu u) (X.Wu u') t.pt.1 = 0 := by
      have hψ1 : ∀ s, ‖X.psiInfU u' s‖ = 1 := psiInfU_norm X u'
      have hcc : ∀ b : ℂ, ‖b‖ = 1 → b * starRingEnd ℂ b = 1 := fun b hb => by
        rw [Complex.mul_conj', hb]; simp
      unfold OO
      refine hA X.B.I.Ginf (Formalism.L2.SG.ProjRows.muInf X.B.I) (Rsub hG t)
        (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin) _
        (fun r => X.psiInfU u r * starRingEnd ℂ (X.psiInfU u' (t.pt.1⁻¹ * r * t.pt.1))) _ Ω
        (h1 D X Y u u' t) hΓR (h2 D X Y u u' t) (h3 D X Y u u' t) ?_ ?_ ?_ hχ ?_ hΩ
      · exact ((psiInfU_cont X u).mul (continuous_star.comp ((psiInfU_cont X u').comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).continuousOn
      · intro r hr r' hr'
        have e : t.pt.1⁻¹ * (r * r') * t.pt.1 = (t.pt.1⁻¹ * r * t.pt.1) * (t.pt.1⁻¹ * r' * t.pt.1) := by group
        rw [e, ((hG D X u).2.1 r hr.1 r' hr'.1).2, ((hG D X u').2.1 _ hr.2 _ hr'.2).2, map_mul]
        ring
      · intro s hs
        rw [hC D X Y u u' t.lam t.lam' t.mem t.mem' t.rep s hs]
        exact hcc _ (hψ1 _)
      · intro r hr x
        have e2 : t.pt.1⁻¹ * (r * x) = (t.pt.1⁻¹ * r * t.pt.1) * (t.pt.1⁻¹ * x) := by
          simp only [mul_assoc, mul_inv_cancel_left]
        rw [wu_N X u hr.1, e2, wu_N X u' hr.2, rankOneInnerOperator_smul_smul]
    rw [hOO, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  ·
    push Not at hχ
    let F : X.B.I.Ginf → (X.Vpi u' →L[ℂ] X.Vpi u) := fun x => rk1 (X.Wu u (h * x)) (X.Wu u' (t.pt.1⁻¹ * x))
    have hFinv : ∀ r ∈ Rsub hG t, ∀ x, F (r * x) = F x := by
      intro r hr x
      have e2 : t.pt.1⁻¹ * (r * x) = (t.pt.1⁻¹ * r * t.pt.1) * (t.pt.1⁻¹ * x) := by
        simp only [mul_assoc, mul_inv_cancel_left]
      show rk1 (X.Wu u (h * (r * x))) (X.Wu u' (t.pt.1⁻¹ * (r * x))) = rk1 (X.Wu u (h * x)) (X.Wu u' (t.pt.1⁻¹ * x))
      rw [hWh, wu_N X u hr.1, map_smul, ← hWh, e2, wu_N X u' hr.2, rankOneInnerOperator_smul_smul, hχ r hr, one_smul]
    have hFint : IntegrableOn F Ω (Formalism.L2.SG.ProjRows.muInf X.B.I) := by
      have := (ContinuousLinearMap.compL ℂ (X.Vpi u') (X.Vpi u) (X.Vpi u) (X.piU u h)).integrable_comp hI
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      show (X.piU u h).comp (rk1 _ _) = rk1 _ _
      rw [comp_rk1, hWh]
    obtain ⟨ν, hσ, hne, hcon, hfin, hleft, hinv, hconj⟩ := hRH D X Y u u' t hr hGt hχ h hh
    have := ROsub_countable X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin
    have key := hS X.B.I.Ginf (Formalism.L2.SG.ProjRows.muInf X.B.I) (Rsub hG t)
      (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin) (X.Vpi u' →L[ℂ] X.Vpi u) F Ω h ν
      (h1 D X Y u u' t) hΓR (h3 D X Y u u' t) (hFN D X Y u u' t h hh) hσ hne hcon hfin hleft hinv hconj
      hFinv hΩ hFint
    rw [setIntegral_image_mul _ h⁻¹ Ω F] at key

    let A := piIsoT X u h hS1
    let B := piIsoT X u' _ hS2
    let L : (X.Vpi u' →L[ℂ] X.Vpi u) ≃L[ℂ] (X.Vpi u' →L[ℂ] X.Vpi u) :=
      ContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℂ (X.Vpi u')) A.toContinuousLinearEquiv
    let L' : (X.Vpi u' →L[ℂ] X.Vpi u) ≃L[ℂ] (X.Vpi u' →L[ℂ] X.Vpi u) :=
      ContinuousLinearEquiv.arrowCongr B.symm.toContinuousLinearEquiv (ContinuousLinearEquiv.refl ℂ (X.Vpi u))
    have hL : ∀ T, L T = (X.piU u h).comp T := fun T => by ext ξ; rfl
    have hL' : ∀ T, L' T = T.comp (B.toContinuousLinearEquiv : X.Vpi u' →L[ℂ] X.Vpi u') := fun T => by ext ξ; rfl
    have hB : (B.toContinuousLinearEquiv : X.Vpi u' →L[ℂ] X.Vpi u') = X.piU u' (t.pt.1⁻¹ * h * t.pt.1) := by
      ext ξ; rfl
    unfold OO
    rw [← hL, ← hB, ← hL', ← L.integral_comp_comm, ← L'.integral_comp_comm]
    simp only [hL, hL', comp_rk1, rankOne_map_left_eq_comp, ← hWh]
    refine key.trans ?_
    congr 1
    funext x
    show rk1 (X.Wu u (h * (h⁻¹ * x))) (X.Wu u' (t.pt.1⁻¹ * (h⁻¹ * x))) = rk1 (X.Wu u x) (B.symm (X.Wu u' (t.pt.1⁻¹ * x)))
    rw [mul_inv_cancel_left]
    congr 1
    rw [LinearIsometryEquiv.eq_symm_apply]
    show X.piU u' (t.pt.1⁻¹ * h * t.pt.1) (X.Wu u' (t.pt.1⁻¹ * (h⁻¹ * x))) = X.Wu u' (t.pt.1⁻¹ * x)
    rw [← hWh']
    congr 1
    group
end Formalism.L2.SG.FixedDecomposition
