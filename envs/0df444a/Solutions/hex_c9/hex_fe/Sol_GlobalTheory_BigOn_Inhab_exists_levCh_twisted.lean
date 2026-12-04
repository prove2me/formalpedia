-- Prove2me | solution 1 for GlobalTheory.BigOn.Inhab.exists_levCh_twisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:45:44.815579+00:00
-- url     : https://prove2.me/submissions/714ec053-a2e2-4a2b-9895-325ec6073bfd

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_5c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedCmTypeHeckeCharOnHost
import Definitions.hex_bc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveCharacterOfIsCyclic
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_2e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMuZeroCharactersOfSplitTypePrimesAl
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_2d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostDeltaCharacterInertialOrderFifteenExists
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_fa.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValPowClassNumber
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_41.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
import Theorems.hex_2f.hex_4e.Thm_GlobalTheory_BigOn_Inhab_mem_aboveK
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_BigOn_Inhab_overP_of_under
import Theorems.hex_fa.hex_e6.Thm_GlobalTheory_BigOn_Inhab_aboveK_nonempty
import Theorems.hex_b4.hex_a8.Thm_GlobalTheory_BigOn_Inhab_isTwistPlaces_aboveK
import Theorems.hex_9c.hex_1a.Thm_GlobalTheory_BigOn_Inhab_overP_iff
import Theorems.hex_4a.hex_39.Thm_GlobalTheory_BigOn_Inhab_not_unrAt_iff
import Theorems.hex_bf.hex_7d.Thm_GlobalTheory_BigOn_Inhab_off_special
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_07.hex_9c.Thm_Formalism_HC_Der_splitK
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_ec.hex_63.Thm_Formalism_L2_Host_isPsi_one
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_CoverHalf_not_mem_of_coprime
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_91.hex_a8.Thm_GlobalTheory_LevelChoices_exists_levCh
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Inhab
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem.Chr
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.BigOn.Inhab
theorem _root_.solution (C : CharFrame D) (h₁ : SplitsC D.host.E D.host.pde) (h₂ : SplitsC D.host.E D.host.pde')
    (c₁ : D.host.cls D.host.pde = PrimeClass.splitK) (c₂ : D.host.cls D.host.pde' = PrimeClass.splitK)
    (P₁ P₂ : HeightOneSpectrum (𝓞 D.host.K)) (hP₁ : ((D.host.pde : ℕ) : 𝓞 D.host.K) ∈ P₁.asIdeal)
    (hP₂ : ((D.host.pde' : ℕ) : 𝓞 D.host.K) ∈ P₂.asIdeal) :
    ∃ Lc : LevCh D (Option Bool), Lc.C = C ∧ Lc.Is none ∧ Lc.xiH (some false) = C.del ∧ Lc.xiH (some true) = C.del' ∧
      Lc.Q (some false) = aboveF (L := D.host.E) D.host.K P₁ ∧ Lc.Q (some true) = aboveF (L := D.host.E) D.host.K P₂ := by
  let p : Bool → ℕ := fun b => cond b D.host.pde' D.host.pde
  let P : Bool → HeightOneSpectrum (𝓞 D.host.K) := fun b => cond b P₂ P₁
  let δ : Bool → HChar D.host.E := fun b => cond b C.del' C.del
  have hpp : ∀ b, (p b).Prime := fun b => by cases b; exacts [D.host.pde_prime, D.host.pde'_prime]
  have hs : ∀ b, SplitsC D.host.E (p b) := fun b => by cases b; exacts [h₁, h₂]
  have hP : ∀ b, ((p b : ℕ) : 𝓞 D.host.K) ∈ (P b).asIdeal := fun b => by cases b; exacts [hP₁, hP₂]
  have hδ : ∀ b, IsDelta (H := D.host) (p b) (δ b) := fun b => by cases b; exacts [C.isDel, C.isDel']
  have hown : ∀ b, p b = D.host.pde ∨ p b = D.host.pde' := fun b => by cases b; exacts [Or.inl rfl, Or.inr rfl]
  have hc : ∀ b, D.host.cls (p b) = PrimeClass.splitK := fun b => by cases b; exacts [c₁, c₂]
  have hg : ∀ b i, p b ≠ D.host.g i := fun b i => by cases b; exacts [(D.host.pde_ne_g i).1, (D.host.pde_ne_g i).2]
  have hsame : ∀ b b' (w : HeightOneSpectrum (𝓞 D.host.E)), OverP D.host (p b) w → OverP D.host (p b') w → b = b' := by
    intro b b' w h h'
    by_contra hne
    refine GlobalTheory.CoverHalf.not_mem_of_coprime w.isPrime.ne_top ((Nat.coprime_primes (hpp b) (hpp b')).2 ?_) h h'
    cases b <;> cases b'
    exacts [absurd rfl hne, D.host.pde_ne, D.host.pde_ne.symm, absurd rfl hne]
  have hex : ∀ b, ∃ w, OverP D.host (p b) w := fun b =>
    let ⟨w, hw⟩ := aboveK_nonempty (P b)
    ⟨w, overP_of_under (hP b) (mem_aboveK.1 hw)⟩
  have hone : ∀ w, (1 : HChar D.host.E).UnrAt w := fun _ _ _ => rfl
  obtain ⟨Lc, a1, a2, a3, -, a5⟩ := GlobalTheory.LevelChoices.exists_levCh D C (Option Bool) none (fun t => t.elim 1 δ)
    (fun t => t.elim ∅ fun b => aboveF (L := D.host.E) D.host.K (P b))
    (by
      rintro (_ | b) (_ | b') h
      · rfl
      · obtain ⟨w, hw⟩ := hex b'
        exact absurd ((show (1 : HChar D.host.E) = δ b' from h) ▸ hone w) ((not_unrAt_iff (hδ b') w).2 hw)
      · obtain ⟨w, hw⟩ := hex b
        exact absurd ((show δ b = (1 : HChar D.host.E) from h) ▸ hone w) ((not_unrAt_iff (hδ b) w).2 hw)
      · obtain ⟨w, hw⟩ := hex b
        have h1 := (not_unrAt_iff (hδ b) w).2 hw
        rw [show δ b = δ b' from h] at h1
        rw [hsame b b' w hw ((not_unrAt_iff (hδ b') w).1 h1)])
    rfl
    (by
      rintro (_ | b)
      exacts [⟨1, one_pos, one_pow 1⟩, (hδ b).fin])
    (by
      rintro (_ | b)
      exacts [(isPsi_one (H := D.host) 2).triv, (hδ b).triv])
    (by
      rintro (_ | b)
      exacts [fun _ _ _ _ => rfl, (hδ b).tame])
    (by
      rintro (_ | b)
      exacts [fun _ h => absurd h (Finset.notMem_empty _), isTwistPlaces_aboveK (hpp b) (hs b) (hP b) (hg b)])
    (by
      rintro (_ | b) w hw
      exacts [absurd hw (Finset.notMem_empty _), off_special (hown b) (hc b) (overP_of_under (hP b) (mem_aboveK.1 hw))])
    (by
      intro q hq
      obtain ⟨b, rfl⟩ : ∃ b, q = p b := by
        rcases hq with h | h
        exacts [⟨false, h⟩, ⟨true, h⟩]
      refine ⟨P b, ?_⟩
      rintro (_ | b') w hw h
      · exact absurd hw (Finset.notMem_empty _)
      · rw [hsame b b' w h (overP_of_under (hP b') (mem_aboveK.1 hw))]
        exact mem_aboveK.1 hw)
    (by
      rintro (_ | b) w
      · exact iff_of_false (fun h => h (hone w)) (by simp)
      · exact (not_unrAt_iff (hδ b) w).trans (overP_iff (hpp b) (hs b) (hP b) w))
  exact ⟨Lc, a1, a5, by rw [a2]; rfl, by rw [a2]; rfl, by rw [a3]; rfl, by rw [a3]; rfl⟩
end GlobalTheory.BigOn.Inhab
