-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.gen_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:45.881856+00:00
-- url     : https://prove2.me/submissions/9f099e4d-988f-4907-92f6-aa8cce424135

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_47.hex_9b.Thm_GlobalTheory_ToricDistribution_exists_complex_char
import Theorems.hex_16.hex_34.Thm_GlobalTheory_ToricDistribution_map_eq
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_ToricDistribution_eq_inv
import Theorems.hex_f5.hex_52.Thm_GlobalTheory_ToricDistribution_host_unram
import Theorems.hex_f1.hex_af.Thm_GlobalTheory_ToricDistribution_host_unramFin
import Theorems.hex_5b.hex_bd.Thm_GlobalTheory_ToricDistribution_exists_emb
import Theorems.hex_3d.hex_65.Thm_GlobalTheory_ToricDistribution_exists_exponent
import Theorems.hex_37.hex_70.Thm_GlobalTheory_ToricDistribution_unrAt_of_corr
import Theorems.hex_58.hex_53.Thm_GlobalTheory_ToricDistribution_isValChar_mul
import Theorems.hex_26.hex_bc.Thm_GlobalTheory_ToricDistribution_exists_isHeckeL
import Theorems.hex_1f.hex_2a.Thm_GlobalTheory_ToricDistribution_thEval_eq
import Theorems.hex_b7.hex_93.Thm_GlobalTheory_ToricDistribution_conjPl_iff
import Theorems.hex_c6.hex_09.Thm_GlobalTheory_ToricDistribution_below_eq_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3c.hex_27.Thm_GlobalTheory_CMVal_expAt_zero_iff
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9f.hex_8a.Thm_GlobalTheory_ToricDenom_over_below
import Theorems.hex_f4.hex_54.Thm_GlobalTheory_ToricDenom_placesBelow_splitCoprimeConductor_of_admissible
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_64.hex_98.Thm_GlobalTheory_ToricDistribution_absNorm_split
import Theorems.hex_87.hex_c4.Thm_GlobalTheory_ToricDistribution_exists_corr
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_ToricDistribution_normV_eq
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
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
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
open GlobalTheory.Mem.Chr
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
open Classical
namespace GlobalTheory.ToricDistribution
theorem _root_.solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) (hL : ToricSumFormula) (ht : IsToricElt X) : BlochKatoReduction.Gen.adm10 X := by
  intro i hi Q hQ lam s hs P Pb hP hPb hne hconj k ψ σ hσ
  have : IsCMField D.host.E := D.host.isCMField_hostE
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans zero_le_one hs.2.1)
  obtain ⟨ι₀, -, hι⟩ := ht i hi
  obtain ⟨I, _, φ, κ, 𝔣, χ, u, hD, h𝔣, hX, -, hth⟩ := hι lam s hs
  generalize atSide X (X.sideL i lam) ι₀ = ι at hX hth
  obtain ⟨art, ha⟩ := hA D.host.E N.Om
  have hmem : ∀ v, v ∈ (Q.erase P).erase Pb ↔ v ∈ Q ∧ below v ≠ below P := fun v => by
    rw [Finset.mem_erase, Finset.mem_erase, Ne, Ne, Ne, below_eq_iff hconj]
    tauto
  generalize_proofs _ hsub
  generalize (Q.erase P).erase Pb = Q' at *
  have hQ' : BlochKatoReduction.Gen.QOk X i Q' := ⟨fun v hv => hQ.1 v (hsub hv), hQ.2.1.mono_left hsub, fun v hv v' h =>
    (hmem v').2 ⟨hQ.2.2 v (hsub hv) v' h, by
      rw [(below_eq_iff h v').2 (Or.inr rfl)]
      exact ((hmem v).1 hv).2⟩⟩
  have hnot : below P ∉ belowSet Q' := fun h => by
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 h
    exact ((hmem v).1 hv).2 e
  have hins : belowSet Q = insert (below P) (belowSet Q') := by
    ext v
    simp only [belowSet, Finset.mem_insert, Finset.mem_image, hmem]
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases e : below w = below P
      · exact Or.inl e
      · exact Or.inr ⟨w, ⟨hw, e⟩, rfl⟩
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨P, hP, rfl⟩
      · exact ⟨w, hw.1, rfl⟩
  obtain ⟨J, hJ⟩ := exists_emb X i k
  obtain ⟨n, hn⟩ := exists_exponent X i Q'
  obtain ⟨r, hr⟩ := exists_complex_char ι
    ((Units.map (J.comp (algebraMap (X.Ok i k) (FractionRing (X.Ok i k)))).toMonoidHom).comp ψ)
    (pow_ne_zero n (X.lPrime i).out.ne_zero) fun x => by rw [← map_pow, hn, map_one]
  obtain ⟨ξ, hξ'⟩ := exists_corr (r := r.comp (X.art i Q')) ha
    (Subgroup.isOpen_mono (fun g hg => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hg, map_one]) (X.art_cont i Q'))
  have hξ : Corr art ((r.comp (X.res i Q Q' hsub)).comp (X.art i Q)) ξ := by
    rwa [MonoidHom.comp_assoc, X.res_art]
  have hv := isValChar_mul ha hξ hQ h𝔣 hD.2.2.2.2.2
  have hv' := isValChar_mul ha hξ' hQ' h𝔣 hD.2.2.2.2.2
  have hb := hD.2.2.2.2.1
  obtain ⟨Λ, hΛ⟩ := exists_isHeckeL hb (placesBelow_splitCoprimeConductor_of_admissible hQ h𝔣).1 hv
  obtain ⟨Pq, hPq, hPP⟩ : ∃ Pq : HeightOneSpectrum (OF D.host.E) → HeightOneSpectrum (𝓞 D.host.E),
      (∀ q ∈ belowSet Q, Over (Pq q) q) ∧ Pq (below P) = P := by
    have : ∀ q : HeightOneSpectrum (OF D.host.E), ∃ w, (q ∈ belowSet Q → Over w q) ∧ (q = below P → w = P) := fun q => by
      by_cases e : q = below P
      · exact ⟨P, fun _ => e ▸ over_below P, fun _ => rfl⟩
      · by_cases e' : q ∈ belowSet Q
        · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 e'
          exact ⟨w, fun _ => over_below w, fun h => absurd h e⟩
        · exact ⟨P, fun h => absurd h e', fun _ => rfl⟩
    choose Pq h1 h2 using this
    exact ⟨Pq, h1, h2 _ rfl⟩
  have hc : ∀ T, condQ 𝔣 T ≠ ⊥ := fun T => mul_ne_zero hb.1 (Finset.prod_ne_zero_iff.2 fun q _ => q.ne_bot)
  have t1 := hL _ I φ hD.1 s κ 𝔣 _ _ Pq Λ host_unramFin hD.2.2.1 hb (placesBelow_splitCoprimeConductor_of_admissible hQ h𝔣).1 hv hPq hΛ
  have t2 := hL _ I φ hD.1 s κ 𝔣 _ _ Pq Λ host_unramFin hD.2.2.1 hb (placesBelow_splitCoprimeConductor_of_admissible hQ' h𝔣).1 hv'
    (fun q hq => hPq q (hins ▸ Finset.mem_insert_of_mem hq)) hΛ
  obtain ⟨_, π, T, hπ, hT, hδ⟩ := hth Q hQ
  obtain ⟨_, π', T', hπ', hT', hδ'⟩ := hth Q' hQ'
  have e1 := thEval_eq ha hξ (ψ := ψ.comp (X.res i Q Q' hsub)) hJ (fun x => hr _) (hc _) hπ hT hδ t1
  have e2 := thEval_eq ha hξ' (ψ := ψ) hJ hr (hc _) hπ' hT' hδ' t2
  have hPS : P ∉ X.S0 i := Finset.disjoint_left.1 hQ.2.1 hP
  have huξ : ξ.UnrAt P := unrAt_of_corr ha hξ' fun h => ((hmem P).1 h).2 rfl
  have huχ : χ.UnrAt P := by
    have e := (hD.2.2.2.2.2.2.2.2 _ P (over_below P)).2 (Finset.notMem_empty _)
    rwa [expIn, multiplicity_eq_zero.2 fun h => hPS (h𝔣 P h), expAt_zero_iff] at e
  have hN : Ideal.absNorm (below P).asIdeal = normV P :=
    ((normV_eq P).trans (absNorm_split (IsCMField.complexConj D.host.E) (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
      (IsCMField.complexConj_ne_one _) host_unram ((conjPl_iff P Pb).2 hconj) hne)).symm
  apply J.injective
  rw [map_mul, e1, e2, hins, Finset.filter_insert, if_pos (hPP.symm ▸ huχ.mul huξ),
    Finset.prod_insert fun h => hnot (Finset.mem_filter.1 h).1, hPP, hN, ← inv_inv (val (χ * ξ) P : ℂ), eq_inv,
    map_eq, map_mul J, hJ, ← IsScalarTower.algebraMap_apply, map_zpow₀, map_natCast, mul_left_comm (Λ s), map_mul ι,
    map_eq, map_zpow₀, map_natCast, mul_left_comm u]
  congr 2
  rw [Formalism.L2.Host.HChar.val_mul, hξ'.val ha (N.plOm.2 P) huξ hσ, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv,
    map_mul, map_inv₀, eq_inv_of_mul_eq_one_left (hX P hPS)]
  exact congrArg _ (hr _)
end GlobalTheory.ToricDistribution
