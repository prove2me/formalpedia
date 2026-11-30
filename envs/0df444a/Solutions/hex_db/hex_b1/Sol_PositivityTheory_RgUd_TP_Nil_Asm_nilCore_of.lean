-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Asm.nilCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:55:58.75968+00:00
-- url     : https://prove2.me/submissions/0c3d96ec-73c1-47be-a81c-d5fb7f9941fc

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_73.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_Bez2
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_ContinuousHom
import Theorems.hex_6a.hex_c6.Thm_PositivityTheory_RgUd_TP_Nil_Asm_pullH_inv
import Theorems.hex_f7.hex_45.Thm_PositivityTheory_RgUd_TP_Nil_Asm_pullH_kills
import Theorems.hex_8a.hex_96.Thm_PositivityTheory_RgUd_TP_Nil_Asm_polyH_eq
import Theorems.hex_f4.hex_fb.Thm_PositivityTheory_RgUd_TP_Nil_Asm_bo_supp
import Theorems.hex_38.hex_c3.Thm_PositivityTheory_RgUd_TP_Nil_Asm_four_prodH
import Theorems.hex_40.hex_5b.Thm_PositivityTheory_RgUd_TP_Nil_Asm_dZ_le
import Theorems.hex_7e.hex_63.Thm_PositivityTheory_RgUd_TP_Nil_Asm_suppU_of_H
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_e0.hex_8d.Thm_PositivityTheory_RgUd_TP_Nil_Asm_bez2
import Theorems.hex_b1.hex_b1.Thm_PositivityTheory_RgUd_T_Nil_Asm_free_etale_sheaf_zmod_exists_hom_sending_generator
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Nil.Asm
theorem _root_.solution : FourQ k → OrbQ k → FibQ k → BaseQ k → TraceForm k →
    PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k) → NilCore k := by
  intro hF hO hFi hBa hT hU m Z hZ H ξ hξ hinv
  rcases Nat.eq_zero_or_pos (dB0 Z) with h0 | hpos
  · exact hBa m Z hZ h0 ξ hξ hinv
  obtain ⟨t, -, ht⟩ := PositivityTheory.RgUd.T.Nil.Asm.free_etale_sheaf_zmod_exists_hom_sending_generator k
  obtain ⟨𝓕, hF1, hF2, hF3, -, hF5, hF6⟩ := hF hT m Z hZ
  obtain ⟨a, ha, hOa⟩ := hO hT hU m Z hZ hpos t ht
  have hξB : Supp ξ (Bz Z ×ˢ Set.univ) := fun f hf h0 =>
    hξ f hf (fun p hp => h0 p ⟨hp.1.1, hp.2⟩)
  have hη1 := hF1 ξ hξB
  have hη2 := hF2 ξ hξB hinv
  have hη6 := hF6 ξ hξ
  have hηU := suppU_of_H (𝓕 ξ) (H (𝓕 ξ) hη1 hη2)
  obtain ⟨η', hη'S, hη'I, hη'K⟩ := hFi m Z hZ (𝓕 ξ) hη1 hη2 hη6 hηU
  have hb := hη'K t ht a (hOa η' hη'S hη'I)
  have hξU : SuppU ξ (NB Z ×ˢ Set.univ) := fun f hf h0 => hξ f ⟨hf.1, Set.subset_univ _⟩ h0
  have hξI : InvU Z ξ := fun g hg f hf => hinv g hg f ⟨hf.1, Set.subset_univ _⟩
  have ha2 : Kills (polyH t a ξ) UU := hOa ξ hξU hξI
  rw [polyH_eq] at ha2
  have ha3 : Kills ((a.map (Ao Z t)).prod (𝓕 ξ)) UU := by
    have hk := (hF3 _ (bo_supp t a ξ hξB)).mp ha2
    have hag := four_prodH 𝓕 hF5 t a ξ hξB
    intro f hf
    rw [← hag f ⟨hf.1, Set.subset_univ _⟩]
    exact hk f hf
  have hpos' : 0 < nabs k t := GlobalTheory.SplitWeil.nabs_pos k t
  have hc1 : 1 < (nabs k t)⁻¹ := (one_lt_inv₀ hpos').mpr ht
  let K : Submodule ℂ ((Sp k m → ℂ) →ₗ[ℂ] ℂ) :=
    { carrier := {η | Kills η UU}
      add_mem' := by
        intro x y hx hy f hf
        have h1 : x f = 0 := hx f hf
        have h2 : y f = 0 := hy f hf
        simp [h1, h2]
      zero_mem' := by
        intro f _
        simp
      smul_mem' := by
        intro c x hx f hf
        have h1 : x f = 0 := hx f hf
        simp [h1] }
  have hmain : 𝓕 ξ ∈ K := by
    refine bez2 K (pullH t) (pullH t⁻¹) (pullH_inv t).1 (pullH_inv t).2
      (fun η hη => pullH_kills t η hη) (nabs k t)⁻¹ hc1 (dB Z : ℝ) a
      (a.map (fun x => x + (Module.finrank k Z : ℝ))) ?_ (𝓕 ξ) hb ?_
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hy
      have h1 := ha x hx
      have h2 := ha x' hx'
      have hle := dZ_le Z hZ
      have hd : (dB0 Z : ℝ) = (dB Z : ℝ) - (Module.finrank k Z : ℝ) := by
        rw [show dB0 Z = dB Z - Module.finrank k Z from rfl, Nat.cast_sub hle]
      apply ne_of_lt
      linarith
    · have e : ∀ x : ℝ, ((((nabs k t)⁻¹ ^ (dB Z : ℝ) : ℝ)) : ℂ) • pullH t⁻¹ -
          ((((nabs k t)⁻¹ ^ x : ℝ)) : ℂ) • LinearMap.id = Ao Z t x := by
        intro x
        simp only [Ao, Real.rpow_natCast]
      simp only [e]
      exact ha3
  exact (hF3 ξ hξB).mpr hmain
end PositivityTheory.RgUd.TP.Nil.Asm
