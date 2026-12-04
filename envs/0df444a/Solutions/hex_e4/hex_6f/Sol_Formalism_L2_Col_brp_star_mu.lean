-- Prove2me | solution 1 for Formalism.L2.Col.brp_star_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:47:03.426158+00:00
-- url     : https://prove2.me/submissions/65fd02cc-77e0-4c69-95f4-11d92fe5da38

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_5d.hex_83.Def_Formalism_MonomialMeanResidues_ZerosPerVariable
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Theorems.hex_e2.hex_99.Thm_Formalism_L2_Col_brp_starLat_span
import Theorems.hex_7b.hex_b2.Thm_Formalism_L2_Col_brp_star_smulK
import Theorems.hex_8b.hex_55.Thm_Formalism_L2_Col_brp_star_span_top
import Theorems.hex_ee.hex_44.Thm_Formalism_L2_Col_brp_starLat_lattice
import Theorems.hex_d5.hex_1b.Thm_Formalism_L2_Col_brp_starLat_toAdd
import Theorems.hex_56.hex_fe.Thm_Formalism_L2_Col_brp_gram_star
import Theorems.hex_06.hex_80.Thm_Formalism_ExtensionFiltration_log_covolume_slope_mu
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_1e.hex_17.Thm_Formalism_HN_htGram
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8e.hex_90.Thm_Formalism_L2_Col_T2_mu_eq_log_ht
import Theorems.hex_93.hex_5f.Thm_Formalism_L2_Col_isLattice_ne_bot
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_12.hex_52.Thm_Formalism_LFunctionChainParameters_LLcv_covolume_exists
import Theorems.hex_68.hex_b8.Thm_Formalism_LFunctionChainParameters_LLcv_log_covolume_slope_mu
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
variable [IsTotallyComplex K]
namespace Formalism.L2.Col
theorem _root_.solution (hc : ∀ (φ : K →+* ℂ) (x : K), φ (star x) = starRingEnd ℂ (φ x)) (N : Submodule (𝓞 K) (Fin n → K))
    (hN : Submodule.IsLattice K N) (hn : 0 < n) : (stdHL K (starLat K N)).mu = (stdHL K N).mu := by
  classical
  have : Nontrivial (Fin n → K) := Pi.nontrivial_at ⟨0, hn⟩
  set b := Pi.basisFun K (Fin n)
  set X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ := fun _ => 1
  have hX : ∀ v, IsUnit (X v).det := fun _ => by simp [X]
  obtain ⟨j, e, he, heN, hsp⟩ := Formalism.LFunctionChainParameters.LLcv.covolume_exists K (Fin n → K) N
  have hN0 : N ≠ ⊥ := isLattice_ne_bot hN
  obtain ⟨hrk, hj, hdet, -, -⟩ := Formalism.LFunctionChainParameters.LLcv.log_covolume_slope_mu K (Fin n → K) (Fin n) b X hX j e N he hN.fg hN0 hsp
  set e' : Fin j → Fin n → K := fun a => star (e a) with he'def
  have he' : LinearIndependent K e' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h1 : ∑ i, star (g i) • e i = 0 := by
      have := congrArg star hg
      simpa [star_sum, brp_star_smulK, he'def] using this
    have h2 := (Fintype.linearIndependent_iff.1 he) _ h1 a
    simpa using congrArg star h2
  have hrange : Set.range e' = star '' Set.range e := by
    ext x
    simp only [he'def, Set.mem_range, Set.mem_image, exists_exists_eq_and]
  have hL' := brp_starLat_lattice K N hN
  have hspT : Submodule.span K (Set.range e) = ⊤ := hsp ▸ hN.span_eq_top
  have hsp' : Submodule.span K ((starLat K N : Set (Fin n → K))) = Submodule.span K (Set.range e') := by
    rw [hL'.span_eq_top, hrange, brp_star_span_top K _ hspT]
  have hN0' : starLat K N ≠ ⊥ := isLattice_ne_bot hL'
  obtain ⟨hrk', -, hdet', -, -⟩ :=
    Formalism.LFunctionChainParameters.LLcv.log_covolume_slope_mu K (Fin n → K) (Fin n) b X hX j e' (starLat K N) he' hL'.fg hN0' hsp'
  obtain ⟨hG1, hG2⟩ := htGram K (Fin n → K) (Fin n) b X hX j e he
  obtain ⟨hG1', hG2'⟩ := htGram K (Fin n → K) (Fin n) b X hX j e' he'
  have hle : Submodule.span (𝓞 K) (Set.range e) ≤ N := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact heN a)
  have hle' : Submodule.span (𝓞 K) (Set.range e') ≤ starLat K N := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    show star (star (e a)) ∈ N
    rw [star_star]; exact heN a)
  have hG3 := hG2 N hN.fg hle hrk
  have hG3' := hG2' (starLat K N) hL'.fg hle' hrk'
  have hspan' : Submodule.span (𝓞 K) (Set.range e') = starLat K (Submodule.span (𝓞 K) (Set.range e)) := by
    rw [brp_starLat_span, hrange]
  have hI : (Submodule.span (𝓞 K) (Set.range e')).toAddSubgroup.relIndex (starLat K N).toAddSubgroup =
      (Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex N.toAddSubgroup := by
    rw [hspan', brp_starLat_toAdd, brp_starLat_toAdd]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ (starAddEquiv : (Fin n → K) ≃+ (Fin n → K)).injective
  have hdetEq : ∀ v, (gramPl b X v e').det.re = (gramPl b X v e).det.re := by
    intro v
    rw [brp_gram_star K hc v e]
    have := (starRingEnd ℂ).map_det (gramPl b X v e)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this, Complex.conj_re]
  have hht : ht b X (Submodule.span (𝓞 K) (Set.range e')) = ht b X (Submodule.span (𝓞 K) (Set.range e)) := by
    rw [hG1, hG1']
    exact Finset.prod_congr rfl fun v _ => hdetEq v
  have hpos : 0 < ht b X (Submodule.span (𝓞 K) (Set.range e)) := by
    rw [hG1]; exact Finset.prod_pos fun v _ => (hdet v).1
  set I := (Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex N.toAddSubgroup
  have hI0 : (I : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hG3
    linarith
  have hhtN : ht b X (starLat K N) = ht b X N := by
    rw [hI, hht, ← hG3] at hG3'
    exact mul_right_cancel₀ hI0 hG3'
  show muDef b X (starLat K N) = muDef b X N
  rw [T2.mu_eq_log_ht b X hX _ hL'.fg hN0', T2.mu_eq_log_ht b X hX _ hN.fg hN0, hhtN, hrk, hrk']
end Formalism.L2.Col
