-- Prove2me | solution 1 for PI.SchurPlaces.Geo.geomB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:38:53.233943+00:00
-- url     : https://prove2.me/submissions/4daaaa27-fe8b-4fad-82ba-aac2499b2a84

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_90.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmatUnitary
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Theorems.hex_1b.hex_ce.Thm_PI_SchurPlaces_Geo_hJ_symm
import Theorems.hex_2d.hex_40.Thm_PI_SchurPlaces_Geo_hJ_add_right
import Theorems.hex_85.hex_ca.Thm_PI_SchurPlaces_Geo_hJ_sub_right
import Theorems.hex_f0.hex_f1.Thm_PI_SchurPlaces_Geo_hJ_smul_right
import Theorems.hex_f9.hex_f4.Thm_PI_SchurPlaces_Geo_hJ_sum_right
import Theorems.hex_95.hex_c3.Thm_PI_SchurPlaces_Geo_hJ_add_left
import Theorems.hex_b5.hex_87.Thm_PI_SchurPlaces_Geo_hJ_sub_left
import Theorems.hex_fc.hex_89.Thm_PI_SchurPlaces_Geo_hJ_smul_left
import Theorems.hex_1f.hex_27.Thm_PI_SchurPlaces_Geo_hJ_sum_left
import Theorems.hex_13.hex_4d.Thm_PI_SchurPlaces_Geo_hJ_unitary
import Theorems.hex_4a.hex_ce.Thm_PI_SchurPlaces_Geo_smat_apply
import Theorems.hex_40.hex_51.Thm_PI_SchurPlaces_Geo_orth_span
import Theorems.hex_58.hex_64.Thm_PI_SchurPlaces_Geo_spanAt_orth
import Theorems.hex_29.hex_bc.Thm_P2M_PI_SchurPlaces_Geo_spanAt_orth__da845f17489d
import Theorems.hex_0a.hex_85.Thm_PI_SchurPlaces_Geo_spanAt_mono
import Theorems.hex_57.hex_3a.Thm_PI_SchurPlaces_Geo_rvc_mem
import Theorems.hex_7c.hex_a3.Thm_PI_SchurPlaces_Geo_hJ_rvc
import Theorems.hex_5c.hex_41.Thm_PI_SchurPlaces_Geo_hJ_rvc_zero
import Theorems.hex_df.hex_14.Thm_PI_SchurPlaces_Geo_Xplus_span
import Theorems.hex_c2.hex_80.Thm_P2M_PI_SchurPlaces_Geo_uMat_mul__b692b1564435
import Theorems.hex_bf.hex_13.Thm_P2M_PI_SchurPlaces_Geo_uMat_inv_mul___0c37ce14f56f
import Theorems.hex_eb.hex_f1.Thm_P2M_PI_SchurPlaces_Geo_uMat_mul_inv___d50277232dd8
import Theorems.hex_68.hex_ea.Thm_PI_SchurPlaces_Geo_uMat_unit
import Theorems.hex_f3.hex_4f.Thm_PI_SchurPlaces_Geo_sub_one_mulVec_fix
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e5.hex_b2.Thm_Formalism_HermitianLatticeCounting_P_S4aux_orth_span
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_29.hex_ab.Thm_Formalism_L2_SG_Pf_UkEmb_smat_fix
import Theorems.hex_57.hex_44.Thm_Formalism_L2_SG_Pf_UkEmb_smat_mat
import Theorems.hex_50.hex_52.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_left
import Theorems.hex_28.hex_77.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_right
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_87.hex_e1.Thm_PI_SchurPlaces_memU_iff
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
open PI PI.SchurPlaces PI.SchurPlaces.Geo
open PI.SchurPlaces Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SchurPlaces.Geo
theorem _root_.solution (hL : LeviTens) (hW : WfrSpan) (hN : CplxNF) : GeomB := by
  intro D X u u' Λ Λ' q hrel hG

  have hFXp : (lf D (X.Fu u)).fl.Xplus ≤ fixedSubspaceOfRepresentative X q := le_sup_left
  have hF'Xp : (frq X q).fl.Xplus ≤ fixedSubspaceOfRepresentative X q := le_sup_right
  have hFX : (lf D (X.Fu u)).fl.X ≤ fixedSubspaceOfRepresentative X q := le_trans (by unfold FlagG.Xplus; exact le_sup_left) hFXp
  have hF'X : (frq X q).fl.X ≤ fixedSubspaceOfRepresentative X q := le_trans (by unfold FlagG.Xplus; exact le_sup_left) hF'Xp
  have he : ∀ a, X.eX a ∈ (lf D (X.Fu u)).fl.X := by
    intro a
    show X.eX a ∈ (X.Fu u).X
    rw [← X.Fu_e u]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hz : X.zu u ∈ (lf D (X.Fu u)).fl.Xplus := by
    show X.zu u ∈ (X.Fu u).Xplus
    rw [← X.flagZVector u]
    unfold FlagG.Xplus
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hiso := q.2.2.1
  have hfrq : (frq X q).fl = mapFlag q.1.2 hiso (lf D (X.Fu u')).fl := by
    unfold frq mapLF
    rw [dif_pos hiso]
    rfl
  have he' : ∀ a, q.1.2 (X.eX a) ∈ (frq X q).fl.X := by
    intro a
    rw [hfrq]
    have : q.1.2 (X.eX a) = (mapFlag q.1.2 hiso (lf D (X.Fu u')).fl).e a := by
      simp only [mapFlag, lf]; rw [X.Fu_e u']
    rw [this]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hz' : q.1.2 (X.zu u') ∈ (frq X q).fl.Xplus := by
    rw [hfrq]
    have : q.1.2 (X.zu u') = (mapFlag q.1.2 hiso (lf D (X.Fu u')).fl).z := by
      simp only [mapFlag, lf]; exact congrArg _ (X.flagZVector u').symm
    rw [this]
    unfold FlagG.Xplus
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

  obtain ⟨Mq, -, hMv, -, hcrd⟩ := q.2.1
  have hγ : ∀ v p, uMat (q.1.1.1 v) *ᵥ rvc X v p = rvc X v (q.1.2 p) := by
    intro v p
    rw [hMv v]
    show _ *ᵥ rv X.B.I v (X.crd p) = rv X.B.I v (X.crd (q.1.2 p))
    rw [Formalism.L2.SG.Pf.rv_mulVec, ← hcrd]

  have hwp : ∀ v b, ∀ p ∈ (lf D (X.Fu u)).fl.Xplus, hJ (X.B.I.ε v) (rvc X v p) (X.wfr u v b) = 0 := by
    intro v b p hp
    rw [Xplus_span] at hp
    refine orth_span X v _ ?_ p hp
    rintro s (⟨a, rfl⟩ | hs)
    · show hJ _ (rv X.B.I v (X.crd ((X.Fu u).e a))) _ = 0
      rw [X.Fu_e u]
      exact ((X.wfr_perp u v b).1 a).1
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      show hJ _ (rv X.B.I v (X.crd (X.Fu u).z)) _ = 0
      rw [X.flagZVector u]
      exact (X.wfr_perp u v b).2
  have hwp' : ∀ v b, ∀ p ∈ (frq X q).fl.Xplus,
      hJ (X.B.I.ε v) (rvc X v p) (uMat (q.1.1.1 v) *ᵥ X.wfr u' v b) = 0 := by
    intro v b p hp
    rw [Xplus_span, hfrq] at hp
    refine orth_span X v _ ?_ p hp
    rintro s (⟨a, rfl⟩ | hs)
    · show hJ _ (rvc X v (q.1.2 ((lf D (X.Fu u')).fl.e a))) _ = 0
      rw [← hγ, hJ_unitary _ (uMat_unit _)]
      show hJ _ (rv X.B.I v (X.crd ((X.Fu u').e a))) _ = 0
      rw [X.Fu_e u']
      exact ((X.wfr_perp u' v b).1 a).1
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      show hJ _ (rvc X v (q.1.2 ((lf D (X.Fu u')).fl.z))) _ = 0
      rw [← hγ, hJ_unitary _ (uMat_unit _)]
      show hJ _ (rv X.B.I v (X.crd (X.Fu u').z)) _ = 0
      rw [X.flagZVector u']
      exact (X.wfr_perp u' v b).2

  have ex1 : ∀ v b, ∃ x ∈ spanAt X v (lf D (X.Fu u)).fl.X,
      ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) (X.wfr u v b - x) = 0 :=
    fun v b => (hN D X u u' Λ Λ' q hrel hG v).1 _ (hwp v b)
  have ex2 : ∀ v b, ∃ x ∈ spanAt X v (frq X q).fl.X,
      ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) (uMat (q.1.1.1 v) *ᵥ X.wfr u' v b - x) = 0 :=
    fun v b => (hN D X u u' Λ Λ' q hrel hG v).2.1 _ (hwp' v b)
  choose x hx hxo using ex1
  choose x' hx' hx'o using ex2
  have hXXp : ∀ {r : ℕ} {T : D.host.E} (F : FlagG (VS D) r T), F.X ≤ F.Xplus := fun F => by
    unfold FlagG.Xplus; exact le_sup_left
  obtain ⟨wt, hwt⟩ : ∃ wt : ∀ v : InfinitePlace X.B.I.F, Fin D.R.k → Fin X.B.I.n → ℂ,
      ∀ v b, wt v b = X.wfr u v b - x v b := ⟨_, fun _ _ => rfl⟩
  obtain ⟨wt', hwt'⟩ : ∃ wt' : ∀ v : InfinitePlace X.B.I.F, Fin D.R.k → Fin X.B.I.n → ℂ,
      ∀ v b, wt' v b = uMat (q.1.1.1 v) *ᵥ X.wfr u' v b - x' v b := ⟨_, fun _ _ => rfl⟩
  have hwo : ∀ v b, ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) (wt v b) = 0 := by
    intro v b p hp; rw [hwt]; exact hxo v b p hp
  have hwo' : ∀ v b, ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) (wt' v b) = 0 := by
    intro v b p hp; rw [hwt']; exact hx'o v b p hp
  have hxV : ∀ v b, x v b ∈ spanAt X v (fixedSubspaceOfRepresentative X q) := fun v b => spanAt_mono X v hFX (hx v b)
  have hx'V : ∀ v b, x' v b ∈ spanAt X v (fixedSubspaceOfRepresentative X q) := fun v b => spanAt_mono X v hF'X (hx' v b)
  have hwtx : ∀ v c, ∀ y ∈ spanAt X v (fixedSubspaceOfRepresentative X q), hJ (X.B.I.ε v) (wt v c) y = 0 :=
    fun v c => spanAt_orth' X v _ (wt v c) (hwo v c)
  have hxwt : ∀ v c, ∀ y ∈ spanAt X v (fixedSubspaceOfRepresentative X q), hJ (X.B.I.ε v) y (wt v c) = 0 :=
    fun v c => spanAt_orth X v _ (wt v c) (hwo v c)
  have hxwt' : ∀ v c, ∀ y ∈ spanAt X v (fixedSubspaceOfRepresentative X q), hJ (X.B.I.ε v) y (wt' v c) = 0 :=
    fun v c => spanAt_orth X v _ (wt' v c) (hwo' v c)
  have hwfrX : ∀ v a, ∀ y ∈ spanAt X v (lf D (X.Fu u)).fl.X, hJ (X.B.I.ε v) (X.wfr u v a) y = 0 :=
    fun v a => spanAt_orth' X v _ _ (fun p hp => hwp v a p (hXXp _ hp))
  have hwhX : ∀ v a, ∀ y ∈ spanAt X v (frq X q).fl.X,
      hJ (X.B.I.ε v) (uMat (q.1.1.1 v) *ᵥ X.wfr u' v a) y = 0 :=
    fun v a => spanAt_orth' X v _ _ (fun p hp => hwp' v a p (hXXp _ hp))
  have hw : ∀ v b, X.wfr u v b = wt v b + x v b := fun v b => by rw [hwt]; abel
  have hw' : ∀ v b, uMat (q.1.1.1 v) *ᵥ X.wfr u' v b = wt' v b + x' v b := fun v b => by rw [hwt']; abel

  have hon : ∀ v a b, hJ (X.B.I.ε v) (wt v a) (wt v b) = if a = b then 1 else 0 := by
    intro v a b
    have e1 : hJ (X.B.I.ε v) (wt v a) (wt v b) = hJ (X.B.I.ε v) (X.wfr u v a) (wt v b) := by
      rw [hwt v a, hJ_sub_left, hxwt v b (x v a) (hxV v a), sub_zero]
    rw [e1, hwt v b, hJ_sub_right, hwfrX v a (x v b) (hx v b), sub_zero]
    exact X.wfr_on u v a b
  have hon' : ∀ v a b, hJ (X.B.I.ε v) (wt' v a) (wt' v b) = if a = b then 1 else 0 := by
    intro v a b
    have e1 : hJ (X.B.I.ε v) (wt' v a) (wt' v b) =
        hJ (X.B.I.ε v) (uMat (q.1.1.1 v) *ᵥ X.wfr u' v a) (wt' v b) := by
      rw [hwt' v a, hJ_sub_left, hxwt' v b (x' v a) (hx'V v a), sub_zero]
    rw [e1, hwt' v b, hJ_sub_right, hwhX v a (x' v b) (hx' v b), sub_zero, hJ_unitary _ (uMat_unit _)]
    exact X.wfr_on u' v a b

  obtain ⟨K, hK⟩ : ∃ K : InfinitePlace X.B.I.F → Matrix (Fin D.R.k) (Fin D.R.k) ℂ,
      ∀ v c a, K v c a = hJ (X.B.I.ε v) (wt v c) (wt' v a) := ⟨fun v => Matrix.of fun c a => _, fun _ _ _ => rfl⟩
  have KK : ∀ v, (K v)ᴴ * K v = 1 := by
    intro v
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    have yperp := hwo' v a
    obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin X.B.I.n → ℂ,
        ξ = ∑ c, hJ (X.B.I.ε v) (rvc X v (X.fY c)) (wt' v a) • rvc X v (X.eX c) := ⟨_, rfl⟩
    have hee : ∀ a c, hJ (X.B.I.ε v) (rvc X v (X.eX a)) (rvc X v (X.eX c)) = 0 :=
      fun a c => hJ_rvc_zero X v (X.ee a c)
    have hfe : ∀ a c, hJ (X.B.I.ε v) (rvc X v (X.fY a)) (rvc X v (X.eX c)) = if c = a then 1 else 0 := by
      intro a c
      rw [hJ_symm, hJ_rvc, X.ef c a]
      split_ifs <;> simp
    have hze : ∀ c, hJ (X.B.I.ε v) (rvc X v (X.zu u)) (rvc X v (X.eX c)) = 0 := by
      intro c
      rw [hJ_symm, hJ_rvc_zero X v (X.zu_orth u c).1, star_zero]
    have hwe : ∀ b c, hJ (X.B.I.ε v) (X.wfr u v b) (rvc X v (X.eX c)) = 0 := by
      intro b c
      rw [hJ_symm, hwp v b _ (hXXp _ (he c)), star_zero]
    have hexp : ∀ w, hJ (X.B.I.ε v) w (wt' v a - ξ) =
        hJ (X.B.I.ε v) w (wt' v a) - ∑ c, hJ (X.B.I.ε v) (rvc X v (X.fY c)) (wt' v a) *
          hJ (X.B.I.ε v) w (rvc X v (X.eX c)) := by
      intro w
      rw [hξ, hJ_sub_right, hJ_sum_right]
      simp_rw [hJ_smul_right]
    have h1 := hW D X u v (wt' v a - ξ) (fun a' => ⟨?_, ?_⟩) ?_
    rotate_left
    · show hJ _ (rvc X v (X.eX a')) _ = 0
      rw [hexp, yperp _ (hFX (he a'))]
      simp [hee]
    · show hJ _ (rvc X v (X.fY a')) _ = 0
      rw [hexp]
      simp_rw [hfe]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    · show hJ _ (rvc X v (X.zu u)) _ = 0
      rw [hexp, yperp _ (hFXp hz)]
      simp [hze]
    have hcoef : ∀ b, hJ (X.B.I.ε v) (X.wfr u v b) (wt' v a - ξ) = K v b a := by
      intro b
      rw [hexp]
      simp only [hwe, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [hw v b, hJ_add_left, spanAt_orth X v _ _ yperp _ (hxV v b), add_zero, hK]
    simp_rw [hcoef] at h1
    obtain ⟨η, hη⟩ : ∃ η : Fin X.B.I.n → ℂ, η = wt' v a - ∑ c, K v c a • wt v c := ⟨_, rfl⟩
    have hη1 : η = ξ + ∑ c, K v c a • x v c := by
      have e : wt' v a = ξ + ∑ c, K v c a • (wt v c + x v c) := by
        rw [← sub_add_cancel (wt' v a) ξ, h1, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun c _ => by rw [hw v c]
      rw [hη, e]
      simp only [smul_add, Finset.sum_add_distrib]
      abel
    have hηX : η ∈ spanAt X v (lf D (X.Fu u)).fl.X := by
      rw [hη1, hξ]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (rvc_mem X v (he c)))
        (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hx v c))
    have hηp : ∀ p ∈ fixedSubspaceOfRepresentative X q, hJ (X.B.I.ε v) (rvc X v p) η = 0 := by
      intro p hp
      rw [hη, hJ_sub_right, hJ_sum_right, yperp p hp]
      simp [hJ_smul_right, hwo v _ p hp]
    have hηI := (hN D X u u' Λ Λ' q hrel hG v).2.2 η hηX hηp
    have hηw : hJ (X.B.I.ε v) η (wt' v b) = 0 :=
      spanAt_orth X v _ (wt' v b) (fun p hp => hwo' v b p (hF'X (Submodule.mem_inf.1 hp).2)) η hηI
    calc ∑ c, star (K v c a) * K v c b = hJ (X.B.I.ε v) (∑ c, K v c a • wt v c) (wt' v b) := by
          rw [hJ_sum_left]
          simp_rw [hJ_smul_left, hK]
      _ = hJ (X.B.I.ε v) (wt' v a) (wt' v b) := by
          have e : wt' v a = η + ∑ c, K v c a • wt v c := by rw [hη, sub_add_cancel]
          rw [e, hJ_add_left, hηw, zero_add]
      _ = _ := hon' v a b
  have hC : ∀ v, (K v)ᴴ ∈ UJset (allPos D.R.k) := by
    intro v
    rw [memU_iff, Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.1 (KK v)
  refine ⟨fun v => (K v)ᴴ, hC, fun M hM => ?_⟩
  have hMu : ∀ v, (M v)ᴴ * M v = 1 := fun v => (memU_iff _).1 (hM v)
  let h : X.B.I.Ginf := fun v => sUg (X.B.I.ε v) (wt v) (hon v) (M v) (hMu v)
  have hh : ∀ v, uMat (h v) = smat (Formalism.REAL.Jm (X.B.I.ε v)) (wt v) (M v) := fun v => rfl
  have hfix : ∀ v y, (∀ c, hJ (X.B.I.ε v) (wt v c) y = 0) → uMat (h v) *ᵥ y = y :=
    fun v y hy => by rw [hh]; exact smat_fix _ _ (hon v) _ _ hy
  have hfixV : ∀ v, ∀ p ∈ fixedSubspaceOfRepresentative X q, uMat (h v) *ᵥ rvc X v p = rvc X v p :=
    fun v p hp => hfix v _ (fun c => by rw [hJ_symm, hwo v c p hp, star_zero])
  have hfixS : ∀ v, ∀ y ∈ spanAt X v (fixedSubspaceOfRepresentative X q), uMat (h v) *ᵥ y = y :=
    fun v y hy => hfix v y (fun c => hwtx v c y hy)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro v y hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact hfixV v p hp
  · have hS : h ∈ X.SinfU u := by
      show ∀ v, InS _ _ _
      intro v
      refine ⟨fun a => ?_, ?_⟩
      · show (uMat (h v) - 1) *ᵥ rvc X v (X.eX a) ∈ _
        rw [sub_one_mulVec_fix (hfixV v _ (hFX (he a)))]
        exact Submodule.zero_mem _
      · show (uMat (h v) - 1) *ᵥ rvc X v (X.zu u) ∈ _
        rw [sub_one_mulVec_fix (hfixV v _ (hFXp hz))]
        exact Submodule.zero_mem _
    have hmat : ∀ v, matW X.B.I (X.wfr u v) v h = M v := by
      intro v
      funext a b
      show hJ (X.B.I.ε v) (X.wfr u v a) (uMat (h v) *ᵥ X.wfr u v b) = M v a b
      rw [hw v b, Matrix.mulVec_add, hfixS v _ (hxV v b), hJ_add_right, hwfrX v a _ (hx v b), add_zero,
        hw v a, hJ_add_left]
      have e1 : hJ (X.B.I.ε v) (x v a) (uMat (h v) *ᵥ wt v b) = 0 := by
        have hu := hJ_unitary (X.B.I.ε v) (uMat_unit (h v)) (x v a) (wt v b)
        rw [hfixS v _ (hxV v a)] at hu
        rw [hu]
        exact hxwt v b _ (hxV v a)
      rw [e1, add_zero, hh]
      exact smat_mat _ _ (hon v) (M v) a b
    intro y
    rw [hL D X u h hS y]
    simp only [hmat]
  · let h' : X.B.I.Ginf := q.1.1.1⁻¹ * h * q.1.1.1
    have hh' : ∀ v, uMat (h' v) = uMat (q.1.1.1 v)⁻¹ * uMat (h v) * uMat (q.1.1.1 v) := by
      intro v
      show uMat ((q.1.1.1 v)⁻¹ * h v * q.1.1.1 v) = _
      rw [uMat_mul', uMat_mul']
    have hfix' : ∀ v p, q.1.2 p ∈ fixedSubspaceOfRepresentative X q → uMat (h' v) *ᵥ rvc X v p = rvc X v p := by
      intro v p hp
      rw [hh', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hγ, hfixV v _ hp, ← hγ, Matrix.mulVec_mulVec,
        uMat_inv_mul'', Matrix.one_mulVec]
    have hS' : h' ∈ X.SinfU u' := by
      show ∀ v, InS _ _ _
      intro v
      refine ⟨fun a => ?_, ?_⟩
      · show (uMat (h' v) - 1) *ᵥ rvc X v (X.eX a) ∈ _
        rw [sub_one_mulVec_fix (hfix' v _ (hF'X (he' a)))]
        exact Submodule.zero_mem _
      · show (uMat (h' v) - 1) *ᵥ rvc X v (X.zu u') ∈ _
        rw [sub_one_mulVec_fix (hfix' v _ (hF'Xp hz'))]
        exact Submodule.zero_mem _
    have hmat' : ∀ v, matW X.B.I (X.wfr u' v) v h' = (K v)ᴴ * M v * ((K v)ᴴ)ᴴ := by
      intro v
      funext a b
      show hJ (X.B.I.ε v) (X.wfr u' v a) (uMat (h' v) *ᵥ X.wfr u' v b) = _
      rw [Matrix.conjTranspose_conjTranspose]
      have e0 : hJ (X.B.I.ε v) (X.wfr u' v a) (uMat (h' v) *ᵥ X.wfr u' v b) =
          hJ (X.B.I.ε v) (uMat (q.1.1.1 v) *ᵥ X.wfr u' v a) (uMat (h v) *ᵥ (uMat (q.1.1.1 v) *ᵥ X.wfr u' v b)) := by
        rw [← hJ_unitary _ (uMat_unit (q.1.1.1 v)) (X.wfr u' v a), hh']
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (uMat (q.1.1.1 v)) (uMat (q.1.1.1 v)⁻¹), uMat_mul_inv'', Matrix.one_mul]
      have hsa : uMat (h v) *ᵥ wt' v b =
          wt' v b + ∑ c, ((M v - 1) *ᵥ fun d : Fin D.R.k => K v d b) c • wt v c := by
        rw [hh, smat_apply]
        simp only [← hK]
      have hwa : ∀ c, hJ (X.B.I.ε v) (uMat (q.1.1.1 v) *ᵥ X.wfr u' v a) (wt v c) = star (K v c a) := by
        intro c
        rw [hw' v a, hJ_add_left, hxwt v c _ (hx'V v a), add_zero, hK, hJ_symm]
      have lhs : hJ (X.B.I.ε v) (uMat (q.1.1.1 v) *ᵥ X.wfr u' v a)
          (uMat (h v) *ᵥ (uMat (q.1.1.1 v) *ᵥ X.wfr u' v b)) =
          (if a = b then 1 else 0) + ∑ c, star (K v c a) * ((M v - 1) *ᵥ fun d : Fin D.R.k => K v d b) c := by
        have e2 : uMat (h v) *ᵥ (uMat (q.1.1.1 v) *ᵥ X.wfr u' v b) =
            (wt' v b + x' v b) + ∑ c, ((M v - 1) *ᵥ fun d : Fin D.R.k => K v d b) c • wt v c := by
          rw [hw' v b, Matrix.mulVec_add, hfixS v _ (hx'V v b), hsa]
          abel
        rw [e2, hJ_add_right, ← hw' v b, hJ_unitary _ (uMat_unit _), X.wfr_on u' v a b, hJ_sum_right]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hJ_smul_right, hwa, mul_comm]
      have rhs : ((K v)ᴴ * M v * K v) a b =
          (if a = b then 1 else 0) + ∑ c, star (K v c a) * ((M v - 1) *ᵥ fun d : Fin D.R.k => K v d b) c := by
        have hid : (K v)ᴴ * M v * K v = 1 + (K v)ᴴ * ((M v - 1) * K v) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, KK v, ← Matrix.mul_assoc]
          abel
        rw [hid, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
        congr 1
      rw [e0, lhs, rhs]
    intro y
    rw [hL D X u' h' hS' y]
    simp only [hmat']
end PI.SchurPlaces.Geo
