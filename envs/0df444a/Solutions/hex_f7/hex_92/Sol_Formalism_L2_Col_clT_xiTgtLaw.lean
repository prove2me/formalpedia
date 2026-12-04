-- Prove2me | solution 1 for Formalism.L2.Col.clT_xiTgtLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:59.525482+00:00
-- url     : https://prove2.me/submissions/95ff6a8a-6eb6-4cdb-8294-1f739c815654

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_d0.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnfoldEquiv
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
import Theorems.hex_ef.hex_e5.Thm_Formalism_L2_Col_clT_stab0
import Theorems.hex_18.hex_d6.Thm_Formalism_L2_Col_clT_extEnt
import Theorems.hex_66.hex_ae.Thm_Formalism_L2_Col_clT_inX_apply
import Theorems.hex_d1.hex_f2.Thm_Formalism_L2_Col_clT_vec_std
import Theorems.hex_49.hex_2f.Thm_Formalism_L2_Col_clT_bEnt0
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_7a.hex_86.Thm_Formalism_L2_Col_ciSingle_mem
import Theorems.hex_3a.hex_a3.Thm_Formalism_L2_Col_clL_ext_symm
import Theorems.hex_62.hex_a7.Thm_Formalism_L2_Col_clX_R1cond
import Theorems.hex_a9.hex_79.Thm_Formalism_L2_Col_clX_fix_of_ent
import Theorems.hex_3b.hex_81.Thm_Formalism_L2_Col_firstUnfolding_eq_zero_of_not_integral
import Theorems.hex_97.hex_92.Thm_Formalism_L2_Col_firstUnfolding_reduction_eq
import Theorems.hex_f1.hex_08.Thm_Formalism_L2_Col_ocbA_red_exists
import Theorems.hex_29.hex_8d.Thm_Formalism_L2_Col_ocbPhiGS_red
import Theorems.hex_e1.hex_17.Thm_Formalism_L2_Col_ocbPhiGS_supp
import Theorems.hex_a4.hex_ab.Thm_Formalism_L2_Col_ocbRanks_step
import Theorems.hex_48.hex_43.Thm_Formalism_L2_Col_ocbS_atN_comp
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_Col_ocbS_atN_of_lt
import Theorems.hex_c3.hex_75.Thm_Formalism_L2_Col_ocbS_eN_single
import Theorems.hex_19.hex_c7.Thm_Formalism_L2_Col_ocbT_red_symm
import Theorems.hex_3a.hex_90.Thm_Formalism_L2_Col_ocbT_trans
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_12.hex_ec.Thm_Formalism_L2_Col_residue_linearEquiv_apply_eq_sum
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_0c.hex_b3.Thm_P2M_Formalism_L2_Col_ocbS_atN_toLin__e12e146aa77f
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_3e.hex_63.Thm_unfolding_equivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
set_option maxHeartbeats 800000
namespace Formalism.L2.Col
theorem _root_.solution (σ : X.K →+* ℂ) {m2 i : ℕ} (hB : OcbBase Ch sel mu cst m2) (hi : i < m2) (hA : cOf R (i + 1) + 1 ≤ cst.A) :
    XiTgtLaw Ch sel mu cst i := by
  intro P hP κ' hκ' hJ w
  classical
  have hq : ((qOf P.1 : ℕ) : 𝓞 X.E) ∈ P.1.asIdeal := ciQ_mem P.1
  have hu := ciQ_notMem_sq hB.hX hB.hPr hP
  have hp := ciQOf_prime hB.hPr hP
  have hcard := ciCard P.1
  have hq0 : (qOf P.1 : X.E) ≠ 0 := ciQ_ne_zero hu
  have hr := ocbRanks_step (R := R) hB.hm hi
  have hc' : cOf R i = cOf R (i + 1) + 1 := by
    unfold cOf
    have := hB.hm
    omega
  have hPhi : PhiAt Ch mu cst.sharp i P.1 = LocE.PhiGS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k (R.m / 2 - 1)
      (R.k + R.m - 1) R.t (i + 1) (cOf R i) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) := by
    unfold PhiAt
    rw [if_pos hP, hB.sharp]
    rfl
  let Φ : Loc.SF X.E X.K (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)) :=
    LocE.PhiGS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k (R.m / 2 - 1) (R.k + R.m - 1) R.t (i + 1) (cOf R i) (R.N i)
      (cOf R (i + 1)) (R.N (i + 1))
  let Φr := @ocbPhiS (𝓞 X.E ⧸ P.1.asIdeal) (resField P.1) (ocbPsiC Ch σ P.1) (ocbChiC Ch σ P.1) R.k R.m R.t (i + 1) (R.N i)
    (cOf R (i + 1)) (R.N (i + 1))
  have hsupp0 : ∀ y, Φ y ≠ 0 → ∀ l s, l < R.N (i + 1) + cOf R (i + 1) → s < R.N i + cOf R i →
      IntAt P.1 (ocbBEnt (R.N i) (R.N (i + 1)) (qOf P.1) y l s) :=
    fun y hy => ocbPhiGS_supp (psi0P Ch P.1) (chiP Ch P.1) hr hc' y hy
  have hred0 : ∀ y ybar, (∀ l s, l < R.N (i + 1) + cOf R (i + 1) → s < R.N i + cOf R i →
      IntAt P.1 (ocbBEnt (R.N i) (R.N (i + 1)) (qOf P.1) y l s)) →
      (∀ l s, l < R.N (i + 1) + cOf R (i + 1) → s < R.N i + cOf R i →
        Loc.atN (ybar (Loc.eN _ _ s)) l = redP P.1 (ocbBEnt (R.N i) (R.N (i + 1)) (qOf P.1) y l s)) → σ (Φ y) = Φr ybar :=
    fun y ybar hint hrd => ocbPhiGS_red hq hu σ (psi0P Ch P.1) (chiP Ch P.1) hr hc' y ybar hint hrd
  set h₀ := clL_ext (cOf R (i + 1)) κ' with hh₀def
  have hh₀ : h₀ ∈ stabL X.E (R.N (i + 1) + cOf R (i + 1))
      (LocE.lamY P.1 (qOf P.1) (R.N (i + 1)) (cOf R (i + 1)) fun i => i + 1) := (Subgroup.mem_inf.1 hJ).1
  obtain ⟨hbar, hred₀⟩ := ocbA_red_exists hq0 hh₀
  obtain ⟨htsupp, htred⟩ := ocbT_trans hq0 σ hc' hh₀ hred₀ Φ Φr hsupp0 hred0
  obtain ⟨gbar, hgred⟩ := ocbA_red_exists (n := R.N (i + 1)) (c := 0) hq0 (clT_stab0 (q := qOf P.1) hκ')

  have hent : ∀ l s, l < R.N (i + 1) + cOf R (i + 1) → s < R.N (i + 1) + cOf R (i + 1) →
      Loc.atN (hbar (Loc.eN _ (R.N (i + 1) + cOf R (i + 1)) s)) l =
        if l < R.N (i + 1) ∧ s < R.N (i + 1) then redP P.1 (Loc.atN (κ' (Loc.eN X.E (R.N (i + 1)) s)) l)
        else if l = s then 1 else 0 := by
    intro l s hl hs
    rw [(hred₀ l s hl hs).2]
    exact clT_extEnt κ' hl hs
  have hent' : ∀ l s, l < R.N (i + 1) + cOf R (i + 1) → s < R.N (i + 1) + cOf R (i + 1) →
      Loc.atN (hbar.symm (Loc.eN _ (R.N (i + 1) + cOf R (i + 1)) s)) l =
        if l < R.N (i + 1) ∧ s < R.N (i + 1) then redP P.1 (Loc.atN (κ'.symm (Loc.eN X.E (R.N (i + 1)) s)) l)
        else if l = s then 1 else 0 := by
    intro l s hl hs
    rw [ocbT_red_symm hq0 hh₀ hred₀ hl hs, hh₀def, clL_ext_symm]
    exact clT_extEnt κ'.symm hl hs
  obtain ⟨hfix, hvec, hact⟩ := clX_fix_of_ent hbar _ hent
  obtain ⟨hfix', hvec', -⟩ := clX_fix_of_ent hbar.symm _ hent'
  have hR1 : hbar ∈ Loc.R1 (𝓞 X.E ⧸ P.1.asIdeal) (R.N (i + 1)) (cOf R (i + 1)) :=
    ⟨clX_R1cond hbar hfix hvec, clX_R1cond hbar.symm hfix' hvec'⟩
  have hn1 : Loc.n1Arg hbar = 0 := by
    unfold Loc.n1Arg
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [hvec _ (by omega), ocbS_atN_of_lt _ (by omega)]
    simp only [Loc.eN]
    exact if_neg (by simp)
  have hgent : ∀ (l m : Fin (R.N (i + 1))), gbar (Pi.single m 1) l = redP P.1 (Loc.atN (κ' (Loc.eN X.E (R.N (i + 1)) m.1)) l.1) := by
    intro l m
    have h1 := (hgred l.1 m.1 l.2 m.2).2
    have e1 : LocE.scE (R.N (i + 1)) (fun i => i + 1) m.1 = 0 := by unfold LocE.scE; rw [if_pos m.2]
    have e2 : LocE.scE (R.N (i + 1)) (fun i => i + 1) l.1 = 0 := by unfold LocE.scE; rw [if_pos l.2]
    rw [e1, e2, sub_zero, zpow_zero, mul_one] at h1
    calc gbar (Pi.single m 1) l = Loc.atN (gbar (Loc.eN _ (R.N (i + 1) + 0) m.1)) l.1 := by
          rw [ocbS_eN_single (show m.1 < R.N (i + 1) + 0 from m.2), ocbS_atN_of_lt _ (show l.1 < R.N (i + 1) + 0 from l.2)]
          rfl
      _ = _ := h1
  have hg : ∀ x, hbar (Loc.inX _ (R.N (i + 1)) (cOf R (i + 1)) x) = Loc.inX _ (R.N (i + 1)) (cOf R (i + 1)) (gbar x) := by
    intro x
    funext m
    by_cases hm : m.1 < R.N (i + 1)
    · obtain ⟨l', rfl⟩ : ∃ l' : Fin (R.N (i + 1)), m = Fin.castAdd (cOf R (i + 1)) l' := ⟨⟨m.1, hm⟩, Fin.ext rfl⟩
      rw [hact, clT_inX_apply, dif_pos (by simp), residue_linearEquiv_apply_eq_sum gbar x]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [clT_inX_apply, dif_pos (by simp), hgent]
      rfl
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (cOf R (i + 1)), m = Fin.natAdd (R.N (i + 1)) j :=
        ⟨⟨m.1 - R.N (i + 1), by omega⟩, Fin.ext (by simp; omega)⟩
      rw [hfix, clT_inX_apply, clT_inX_apply, dif_neg (by simp), dif_neg (by simp)]

  rw [hPhi, ← clL_ext_symm]
  have hgl : ∀ v ∈ stdAt X.E (R.N (i + 1)) P.1, κ'.symm v ∈ stdAt X.E (R.N (i + 1)) P.1 :=
    fun v hv => (hκ' (κ'.symm v)).1 (by rw [LinearEquiv.apply_symm_apply]; exact hv)
  by_cases hx : ocbXInt P.1 w
  · have hxI' : ocbXInt P.1 (κ'.symm.toLinearMap ∘ₗ w) := by
      intro l s hl hs
      have hv := clT_vec_std (P := P.1) (fun l' hl' => hx l' s hl' hs)
      have h2 := hgl _ hv
      rw [ciMem_stdAt] at h2
      rw [LinearMap.comp_apply, ocbS_atN_of_lt _ hl]
      exact h2 _
    let xbar : (Fin (R.N i) → 𝓞 X.E ⧸ P.1.asIdeal) →ₗ[𝓞 X.E ⧸ P.1.asIdeal] (Fin (R.N (i + 1)) → 𝓞 X.E ⧸ P.1.asIdeal) :=
      Matrix.toLin' (Matrix.of fun l s => redP P.1 (Loc.atN (w (Loc.eN X.E (R.N i) s.1)) l.1))
    have hxR : ocbXRed P.1 w xbar := by
      intro l s hl hs
      show Loc.atN (Matrix.toLin' _ (Loc.eN _ (R.N i) s)) l = _
      rw [ocbS_atN_toLin' _ hl hs]
      rfl
    have hIκ : ∀ l m, l < R.N (i + 1) → m < R.N (i + 1) →
        IntAt P.1 (Loc.atN (κ'.symm.toLinearMap (Loc.eN X.E (R.N (i + 1)) m)) l) := by
      intro l m hl hm
      have hv : Loc.eN X.E (R.N (i + 1)) m ∈ stdAt X.E (R.N (i + 1)) P.1 := by
        rw [ocbS_eN_single hm]
        exact ciSingle_mem _
      have h2 := hgl _ hv
      rw [ciMem_stdAt] at h2
      rw [ocbS_atN_of_lt _ hl]
      exact h2 _
    have hxR' : ocbXRed P.1 (κ'.symm.toLinearMap ∘ₗ w) (gbar.symm.toLinearMap ∘ₗ xbar) := by
      intro l s hl hs
      rw [ocbS_atN_comp _ _ hl hs, ocbS_atN_comp _ _ hl hs,
        redP_sum _ _ fun m _ => (hIκ l m.1 hl m.2).mul (hx m.1 s m.2 hs)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [reduction_mul (hIκ l m.1 hl m.2) (hx m.1 s m.2 hs), ← hxR m.1 s m.2 hs]
      congr 1
      have h3 := ocbT_red_symm (n := R.N (i + 1)) (c := 0) hq0 (clT_stab0 (q := qOf P.1) hκ') hgred hl m.2
      rw [clT_bEnt0 _ _ hl m.2] at h3
      exact h3
    apply σ.injective
    rw [firstUnfolding_reduction_eq hq hu hp hcard hc' σ Φ Φr hsupp0 hred0 (cst.psi P) (fun u => ocbPsiC Ch σ P.1 u)
        (fun a ha => by rw [hB.psi0 P a hP ha]; rfl) hA hB.cst_ok.B_pos _ _ hxI' hxR',
      firstUnfolding_reduction_eq hq hu hp hcard hc' σ _ (fun x => Φr (hbar.symm.toLinearMap ∘ₗ x)) htsupp htred (cst.psi P)
        (fun u => ocbPsiC Ch σ P.1 u) (fun a ha => by rw [hB.psi0 P a hP ha]; rfl) hA hB.cst_ok.B_pos w xbar hx hxR]
    have hres : Loc.E1 (k := 𝓞 X.E ⧸ P.1.asIdeal) (n' := R.N i) (c' := cOf R (i + 1) + 1) (n := R.N (i + 1)) (c := cOf R (i + 1))
        (fun u => ocbPsiC Ch σ P.1 u) (@Finset.univ _ (resFintype P.1)) 1 Φr (gbar.symm.toLinearMap ∘ₗ xbar) =
        Loc.E1 (k := 𝓞 X.E ⧸ P.1.asIdeal) (n' := R.N i) (c' := cOf R (i + 1) + 1) (n := R.N (i + 1)) (c := cOf R (i + 1))
          (fun u => ocbPsiC Ch σ P.1 u) (@Finset.univ _ (resFintype P.1)) 1 (fun x => Φr (hbar.symm.toLinearMap ∘ₗ x)) xbar := by
      letI := resFintype P.1
      have h := unfolding_equivalence _ _ _ _ _ (fun u => ocbPsiC Ch σ P.1 u) (fun a b => AddChar.map_add_eq_mul _ a b) 1 Φr hbar gbar hR1 hg xbar
      rw [show PI.UnfoldEquiv.Loc.n1Arg hbar = 0 from hn1, neg_zero] at h
      simp only [AddChar.map_zero_eq_one, one_mul] at h
      exact h.symm
    rw [hres]
  · have hx' : ¬ ocbXInt P.1 (κ'.symm.toLinearMap ∘ₗ w) := by
      intro h
      apply hx
      intro l s hl hs
      have hv := clT_vec_std (P := P.1) (fun l' hl' => by
        have := h l' s hl' hs
        rwa [LinearMap.comp_apply] at this)
      have h2 := (hκ' _).2 hv
      rw [show κ' (κ'.symm.toLinearMap (w (Loc.eN X.E (R.N i) s))) = w (Loc.eN X.E (R.N i) s) from κ'.apply_symm_apply _,
        ciMem_stdAt] at h2
      rw [ocbS_atN_of_lt _ hl]
      exact h2 _
    rw [firstUnfolding_eq_zero_of_not_integral hc' Φ hsupp0 _ _ _ _ hx', firstUnfolding_eq_zero_of_not_integral hc' _ htsupp _ _ _ _ hx]
end Formalism.L2.Col
