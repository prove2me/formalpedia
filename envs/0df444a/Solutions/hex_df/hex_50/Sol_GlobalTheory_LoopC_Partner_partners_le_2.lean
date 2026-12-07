-- Prove2me | solution 2 for GlobalTheory.LoopC.Partner.partners_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:33.179875+00:00
-- url     : https://prove2.me/submissions/fcf2e3cb-45e2-460b-a616-2c62fd7efcfd

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_LoopC_Partner_cntCl_mono
import Theorems.hex_48.hex_b8.Thm_GlobalTheory_LoopC_Partner_sizes
import Theorems.hex_d0.hex_0a.Thm_GlobalTheory_LoopC_Partner_final_arith
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_64.hex_39.Thm_Formalism_MainNotions_WHyp_Wsp
import Theorems.hex_b3.hex_6b.Thm_Formalism_MainNotions_finrank_hS
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_dc.hex_e2.Thm_GlobalTheory_ClearingDenominatorsInOrder_main
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_DegCnt_FixDisc_main
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_13.hex_27.Thm_GlobalTheory_LoopC_Base_main
import Theorems.hex_b4.hex_d7.Thm_GlobalTheory_LoopC_DetCard_main
import Theorems.hex_43.hex_31.Thm_GlobalTheory_LoopC_FrCount_main
import Theorems.hex_97.hex_b3.Thm_GlobalTheory_LoopC_FrameDet_main
import Theorems.hex_87.hex_d6.Thm_GlobalTheory_LoopC_FrameDiff_mem_orth_iff
import Theorems.hex_0b.hex_72.Thm_GlobalTheory_LoopC_GramSize_main
import Theorems.hex_4b.hex_b5.Thm_GlobalTheory_LoopC_Lifts_main
import Theorems.hex_21.hex_f1.Thm_GlobalTheory_LoopC_Partner_UUE_eq
import Theorems.hex_51.hex_83.Thm_GlobalTheory_LoopC_Partner_UU_le
import Theorems.hex_c4.hex_44.Thm_GlobalTheory_LoopC_Partner_det_seen_le
import Theorems.hex_c5.hex_ca.Thm_GlobalTheory_LoopC_Partner_exists_partner_lift
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_LoopC_Partner_finrank_orth_le
import Theorems.hex_75.hex_76.Thm_GlobalTheory_LoopC_Partner_frame_mem_of_XS
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_LoopC_Partner_mem_seen
import Theorems.hex_23.hex_9e.Thm_GlobalTheory_LoopC_Partner_rk_seen
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_LoopC_Partner_seen_le_L0X
import Theorems.hex_95.hex_20.Thm_GlobalTheory_LoopC_Partner_sup_inf_orth
import Theorems.hex_9f.hex_6e.Thm_GlobalTheory_LoopC_PerpDisc_main
import Theorems.hex_79.hex_99.Thm_GlobalTheory_LoopC_RowSplit_main
import Theorems.hex_b9.hex_c4.Thm_GlobalTheory_LoopC_TermsOver_main
import Theorems.hex_2b.hex_53.Thm_GlobalTheory_LoopC_WMem_main
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_b2.hex_78.Thm_GlobalTheory_SA_IsComp_swap
import Theorems.hex_44.hex_87.Thm_GlobalTheory_SA_IsSig_swap
import Theorems.hex_6c.hex_83.Thm_GlobalTheory_SpanInfEq_main
import Theorems.hex_4c.hex_56.Thm_GlobalTheory_T_count_terms_gramClass_over_sublattice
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution : ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Formalism.MainNotions.S.UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by
  intro Cg cb Cu cT CT C0 A
  obtain ⟨C₀, hC₀⟩ := GlobalTheory.T.count_terms_gramClass_over_sublattice Cg cb Cu cT CT C0 A
  refine ⟨max (max C₀ 37) CT, ?_⟩
  intro D large₂ u u' C' Cl hCl hHyp F0 he hz Λ hΛ F' hterm hgen hrel Z hZ
  have hCC₀ : C₀ ≤ max (max C₀ 37) CT := (le_max_left _ _).trans (le_max_left _ _)
  have hC37 : (37 : ℝ) ≤ max (max C₀ 37) CT := (le_max_right _ _).trans (le_max_left _ _)
  have hCT : CT ≤ max (max C₀ 37) CT := le_max_right _ _
  have hHyp' := hHyp
  obtain ⟨⟨hS0, -, -⟩, hSt, -⟩ := hHyp'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTr, -, -⟩ := hS0
  obtain ⟨hr, -, -, hT3, hT3', -, -, hg0, hg1, -, -, -, -⟩ := hSt
  have hb : 1 ≤ large₂.sc.b := by
    show 1 ≤ Real.exp (large₂.sc.x ^ large₂.sc.eps)
    exact Real.one_le_exp (Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _)
  have hTu : ((Tu D u : ℕ) : ℝ) ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := (hTr u).2
  have hTu' : ((Tu D u' : ℕ) : ℝ) ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := (hTr u').2
  have hT1 : (1 : ℝ) ≤ (Tu D u : ℕ) := by exact_mod_cast (by omega : 1 ≤ Tu D u)
  have hT1' : (1 : ℝ) ≤ (Tu D u' : ℕ) := by exact_mod_cast (by omega : 1 ≤ Tu D u')
  have hTne : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hTne' : ((Tu D u' : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hg : gS D ≠ 0 := by
    unfold gS
    exact Nat.mul_ne_zero hg0.ne_zero hg1.ne_zero
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hΛ' := hΛ
  obtain ⟨-, ⟨hlat, huni, hlift, -⟩, hXS⟩ := hΛ'
  have hterm' := hterm
  obtain ⟨⟨hlift', -, hG'⟩, -, hXS'⟩ := hterm'
  have hfr : ∀ b, frame (lf D F0) b ∈ Λ := frame_mem_of_XS (lf D F0) hlift hXS
  have hfr' : ∀ b, frame F' b ∈ Λ := frame_mem_of_XS F' hlift' hXS'
  have hUUE : UUE Λ (lf D F0) F' = Xplus (lf D F0) ⊔ Xplus F' := UUE_eq (lf D F0) F' hlift hlift' hfr hfr'
  have hW : WHyp D (lf D F0) (Wsp D) := Formalism.MainNotions.WHyp_Wsp D u (by omega) (lf D F0) he hz
  have hRP := GlobalTheory.Mass.RowPerp.main D u F0 he hz
  have hPD := hRP.1.1
  have hInt := (hRP.2 Λ hΛ).1
  have hsz := sizes (D := D) hb (by linarith) hCT hr hT1 hT1' hTu hTu' (ZhatL (lf D F0) F')
  have hszZ := sizes (D := D) hb (by linarith) hCT hr hT1 hT1' hTu hTu' Z
  have hHle : Hp Λ (lf D F0) F' ≤ orth (hS D) (Xplus (lf D F0)) := by
    intro x hx
    unfold Hp at hx
    rw [Formalism.MainNotions.mem_orth_iff] at hx ⊢
    intro y hy
    apply hx y
    show y ∈ UUE Λ (lf D F0) F'
    rw [hUUE]
    exact Submodule.mem_sup_left hy
  have hbot : (Xplus (lf D F0) ⊔ Xplus F') ⊓ orth (hS D) (Xplus (lf D F0) ⊔ Xplus F') = ⊥ :=
    sup_inf_orth (lf D F0).fl F'.fl hG'
  have hHX : Hp Λ (lf D F0) F' ⊓ Xsp (lf D F0) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    have hx3 : x ∈ (Xplus (lf D F0) ⊔ Xplus F') ⊓ orth (hS D) (Xplus (lf D F0) ⊔ Xplus F') := by
      refine Submodule.mem_inf.2 ⟨Submodule.mem_sup_left ?_, ?_⟩
      · exact (le_sup_left : (lf D F0).fl.X ≤ (lf D F0).fl.X ⊔ Submodule.span D.host.E {(lf D F0).fl.z}) hx2
      · rw [← hUUE]
        exact hx1
    rw [hbot] at hx3
    exact hx3
  have hfinV := Formalism.MainNotions.finrank_hS D
  have horth := finrank_orth_le (lf D F0).fl F'.fl hG' hTne hTne'
  have hHpfin : finrank D.host.E (Hp Λ (lf D F0) F') + 2 * (D.R.rS + 1) ≤ finrank D.host.E (hS D).V := by
    unfold Hp
    rw [hUUE]
    exact horth
  have hThle : ∀ (F'' : Fg D ((Tu D u' : ℕ) : D.host.E)) (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
      Th Λ (lf D F0) F' F'' β ≤ Hp Λ (lf D F0) F' := by
    intro F'' β x hx
    unfold Th at hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
    unfold ThPairs at hp
    exact (Submodule.mem_prod.1 (Submodule.mem_inf.1 (Submodule.mem_inf.1 hp).1).1).1
  have hThEq : ∀ (F'' : Fg D ((Tu D u' : ℕ) : D.host.E)) (β : (hS D).V ≃ₗ[D.host.E] (hS D).V),
      s0 Λ (lf D F0) F' F'' β D.R.k = 1 → Th Λ (lf D F0) F' F'' β = Hp Λ (lf D F0) F' := by
    intro F'' β hs
    unfold s0 at hs
    refine Submodule.eq_of_le_of_finrank_le (hThle F'' β) ?_
    omega
  by_cases hne : (Partners D Λ (lf D F0) F' Z).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : cntPartners D Λ (lf D F0) F' Z = 0 := by
      unfold cntPartners cntCl
      rw [hne]
      simp
    rw [h0]
    simp
  obtain ⟨F₁, -, -, -, β₁, -, hs₁⟩ := hne
  have hrank : finrank D.host.E (Hp Λ (lf D F0) F') = D.R.k - 1 := by
    have hE := hThEq F₁ β₁ hs₁
    unfold s0 at hs₁
    rw [hE] at hs₁
    omega
  have hsub : Partners D Λ (lf D F0) F' Z ⊆
      FrSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z (seen D (lf D F0) (Thp Λ (lf D F0) F')) := by
    rintro F'' ⟨hterm'', hgen'', hZ'', β, hpair, hs⟩
    refine ⟨hterm'', hZ'', ?_⟩
    have hterm3 := hterm''
    obtain ⟨⟨hlift'', -, hG''⟩, -, hXS''⟩ := hterm3
    have hfr'' : ∀ b, frame F'' b ∈ Λ := frame_mem_of_XS F'' hlift'' hXS''
    have hTh := hThEq F'' β hs
    intro w hw
    rw [mem_seen] at hw ⊢
    obtain ⟨x, hx, hxw⟩ := hw
    have hxΛ : x ∈ Λ := (Submodule.mem_inf.1 hx).1
    have hxH : x ∈ Hp Λ (lf D F0) F' := (Submodule.mem_inf.1 hx).2
    have hxT : x ∈ Th Λ (lf D F0) F' F'' β := by rw [hTh]; exact hxH
    obtain ⟨y, hy, hxy⟩ := exists_partner_lift hg (lf D F0) F' F'' β hlift hlift' hlift'' hfr hfr' hfr''
      hG'' hgen'' hpair hxΛ hxT
    refine ⟨y, hy, ?_⟩
    have := Submodule.add_mem _ hxw hxy
    rwa [sub_add_sub_cancel] at this
  have hPL0 : seen D (lf D F0) (Thp Λ (lf D F0) F') ≤ L0X D Λ (lf D F0) :=
    seen_le_L0X (lf D F0) (Hp Λ (lf D F0) F') hHle
  have hrk : rkW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) = D.R.k - 1 := by
    rw [← hrank]
    exact rk_seen (lf D F0) hlat hW (Hp Λ (lf D F0) F') hHle hHX
  have hXle : Xplus (lf D F0) ≤ spanE (hS D) (UU Λ (lf D F0) F') := by
    show Xplus (lf D F0) ≤ UUE Λ (lf D F0) F'
    rw [hUUE]
    exact le_sup_left
  have hnd : spanE (hS D) (UU Λ (lf D F0) F') ⊓ orth (hS D) (spanE (hS D) (UU Λ (lf D F0) F')) = ⊥ := by
    show UUE Λ (lf D F0) F' ⊓ orth (hS D) (UUE Λ (lf D F0) F') = ⊥
    rw [hUUE]
    exact hbot
  have hdet : detW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) ≤ NG Λ (lf D F0) F' :=
    det_seen_le (lf D F0) hlat huni hW (fun τ x hx => hPD τ x hx) hInt (UU Λ (lf D F0) F')
      (UU_le (lf D F0) F' hlift hlift') hXle hnd
  have hNG := GlobalTheory.LoopC.FrameDet.main D large₂ u u' C' Cl Cg cb Cu cT CT C0 A hHyp F0 he hz Λ hΛ F' hterm hgen
  have hdetH : detW D (seen D (lf D F0) (Thp Λ (lf D F0) F')) ≤ HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') := by
    rw [hNG] at hdet
    exact hdet.trans hsz.2.2
  have hHh1 : 1 ≤ HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    one_le_mul_of_one_le_of_one_le hsz.1 hszZ.1
  have hHZ : HHZ D large₂.sc.b (max (max C₀ 37) CT) Z ≤
      HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    le_mul_of_one_le_left (by linarith [hszZ.1]) hsz.1
  have hZ'le : HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') ≤
      HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    le_mul_of_one_le_right (by linarith [hsz.1]) hszZ.1
  have hDeH : max 1 (detW D (seen D (lf D F0) (Thp Λ (lf D F0) F'))) ≤
      HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    max_le hHh1 (hdetH.trans hZ'le)
  have hDe3 : max 1 (detW D (seen D (lf D F0) (Thp Λ (lf D F0) F'))) ≤
      (HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z) ^ 3 :=
    hDeH.trans (le_self_pow₀ hHh1 (by norm_num))
  have hcnt := hC₀ (max (max C₀ 37) CT) hCC₀ D large₂ u u' C' Cl hCl hHyp F0 he hz Λ hΛ Z hZ 1 le_rfl hk1
    (seen D (lf D F0) (Thp Λ (lf D F0) F')) hPL0 hrk
    (max 1 (detW D (seen D (lf D F0) (Thp Λ (lf D F0) F'))))
    (HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z)
    (le_max_left _ _) (le_max_right _ _) hHZ hDe3
  have hN0 : 0 ≤ NT D u := by unfold NT; positivity
  have hN : NT D u ≤ HHZ D large₂.sc.b (max (max C₀ 37) CT) (ZhatL (lf D F0) F') * HHZ D large₂.sc.b (max (max C₀ 37) CT) Z :=
    (hsz.2.1 : NT D u ≤ _).trans hZ'le
  have hfin := final_arith (f := D.R.f) hr hN0 hN (le_max_left _ _) hDeH hC37
  calc (cntPartners D Λ (lf D F0) F' Z : ℝ≥0∞)
      ≤ (cntCl (FrSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z (seen D (lf D F0) (Thp Λ (lf D F0) F')))
          (TEqv D Λ (lf D F0)) : ℝ≥0∞) := by
        unfold cntPartners
        exact_mod_cast cntCl_mono hsub _
    _ ≤ _ := hcnt
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin
end GlobalTheory.LoopC.Partner
