-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.weylLaw_lower_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:29:23.594129+00:00
-- url     : https://prove2.me/submissions/f633c46f-0c27-424e-8300-5d89f2b82d96

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_7e.hex_ab.Thm_Formalism_MainNotions_StandardLattice_massIdentity_holds
import Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_StandardLattice_lVal_pos
import Theorems.hex_0b.hex_8d.Thm_Formalism_MainNotions_StandardLattice_three_le_level_of_section_B
import Theorems.hex_d9.hex_2c.Thm_Formalism_MainNotions_StandardLattice_prod_over_tau_eq_prod_range
import Theorems.hex_cd.hex_d4.Thm_Formalism_MainNotions_StandardLattice_sum_over_tau_eq_sum_range
import Theorems.hex_37.hex_b1.Thm_Formalism_MainNotions_StandardLattice_mass_pos_alt
import Theorems.hex_32.hex_43.Thm_Formalism_MainNotions_StandardLattice_index_ratio_bounds
import Theorems.hex_da.hex_6b.Thm_Formalism_MainNotions_StandardLattice_place_data_under_section_B
import Theorems.hex_1b.hex_ef.Thm_Formalism_MainNotions_StandardLattice_dim_weyl_line_eq
import Theorems.hex_d4.hex_e7.Thm_Formalism_MainNotions_StandardLattice_mass_eq_mass_mul_ratio_prod
import Theorems.hex_5b.hex_17.Thm_Formalism_MainNotions_StandardLattice_dual_degree_word_eq
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_42.hex_31.Thm_Formalism_LogVandermondeBounds_vandermonde_place_lower_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (eps C0 : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) :
    ∃ C : ℝ, ∀ (D : D7) (sc : Scale) (C3 : ℝ), sc.eps = eps → MassRatio₂ D → Conclusion4a D → PartFourSectionBData D sc C3 C0 →
      ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataB D sc C0 Δ w → ∀ u : D.what₂.Word,
        lowB D sc C w ≤ logXuD D u := by
  obtain ⟨C, hC⟩ := Formalism.LogVandermondeBounds.vandermonde_place_lower_bound eps (max C0 0) h1 h2 (le_max_right _ _)
  refine ⟨C, fun D sc C3 he h2b h4a h4B Δ w hB u => ?_⟩
  subst he
  let _ := D.host.cmStar
  have hk := D.R.k_ge
  have hm := D.R.two_le_m
  have hg := three_le_level_of_section_B D sc C0 Δ w hB
  have hpl := place_data_under_section_B D sc C0 Δ w hB u
  have hlow := (h4B Δ w hB).2.2.2
  obtain ⟨b1, b2, -, -, b5, -, b7, -⟩ := hB
  have hv : 0 < D.host.v := lt_of_lt_of_le Real.pi_pos b1
  obtain ⟨i1, i2, i3, -⟩ := index_ratio_bounds D h4a hg
  have hg1 : ∀ i, (1 : ℝ) ≤ (D.host.g i : ℝ) := fun i => by exact_mod_cast (D.host.g_prime i).one_lt.le
  have key := hC sc.x sc.one_lt_alt.le D.R.f D.R.m D.R.k D.host.v Δ (D.host.g 0 : ℝ) (D.host.g 1 : ℝ)
    (fun n => uN D u (tauOf D n)) (fun n => vN D (tauOf D n)) (fun n => bN D (tauOf D n))
    (fun n j => w j (tauOf D n)) (DstarD D) (duStarU D u) (massI D D.R.k) (massI D D.R.r)
    (idxSig D (D.host.g 0) (D.host.g 1)) (idxPi D (D.host.g 0) (D.host.g 1))
    (fun M => Formalism.HermitianLatticesTheory.lValEta D.host.E M)
    (degree_pos_alt D) (by omega) (by omega)
    (le_trans b5 (Real.rpow_le_rpow_of_exponent_le sc.one_lt_alt.le (le_max_left _ _)))
    b1 b2 b7 (hg1 0) (hg1 1) (fun n _ => hpl (tauOf D n))
    (mass_pos_alt D h2b hv _ (by omega))
    (mass_pos_alt D h2b hv _ (by have := D.R.r_eq; omega)) i2 i1
    (fun M hM => ⟨lVal_pos D M (by have := (Finset.mem_Ico.1 hM).1; omega),
      massIdentity_holds D M (by have := (Finset.mem_Ico.1 hM).1; omega)⟩)
    (mass_eq_mass_mul_ratio_prod D h2b hv) i3
    (by
      unfold DstarLow at hlow
      rw [prod_over_tau_eq_prod_range] at hlow
      simp only [dim_weyl_line_eq] at hlow
      exact hlow)
    (dual_degree_word_eq D u)
  unfold lowB logXuD logXu
  rw [Fin.sum_univ_two]
  simp only [sum_over_tau_eq_sum_range D]
  exact key
end Formalism.MainNotions.StandardLattice
