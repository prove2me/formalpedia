-- Prove2me | solution 1 for GlobalTheory.GreenSeries.green_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:34:29.272308+00:00
-- url     : https://prove2.me/submissions/91cacdee-ffa5-4679-b02b-2d436555a0c2

import Mathlib
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
import Definitions.hex_56.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFactorsOfMonic
import Theorems.hex_35.hex_19.Thm_GlobalTheory_GreenSeries_genericOfWh
import Theorems.hex_cb.hex_9b.Thm_GlobalTheory_GreenSeries_whHcL
import Theorems.hex_77.hex_86.Thm_GlobalTheory_GreenSeries_degHcL
import Theorems.hex_f1.hex_5b.Thm_GlobalTheory_GreenSeries_labelsOfEq
import Theorems.hex_f5.hex_48.Thm_GlobalTheory_GreenSeries_monic_of_factor
import Theorems.hex_64.hex_03.Thm_GlobalTheory_GreenSeries_prod_factors_of_monic
import Theorems.hex_84.hex_bc.Thm_GlobalTheory_GreenSeries_isPrimeLab_of_factor
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_e7.Thm_GlobalTheory_BadShare_mem_sqSet
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_GLm_MirStep_E_coe
import Theorems.hex_11.hex_ed.Thm_GlobalTheory_GLq_IpCuspProd_ip_hcL_cusp
import Theorems.hex_8f.hex_b0.Thm_GlobalTheory_GLq_LabelModel_inhab
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_Published_GreenCuspidal_green
import Theorems.hex_f1.hex_80.Thm_GlobalTheory_charDec
import Theorems.hex_12.hex_78.Thm_GlobalTheory_gl_list_product_perm_char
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.GLm.MirStep.E_coe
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
open Polynomial GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.GreenSeries
namespace GlobalTheory.GreenSeries
theorem _root_.solution : GlobalTheory.Published.GreenCuspidal → GlobalTheory.Published.GreenSeriesSt := by
  intro hG g _ N
  obtain ⟨L⟩ := GlobalTheory.GLq.LabelModel.inhab g
  have H : ∀ d, ∃ τ : (ZMod g)[X] → Gn g d → ℂ, 0 < d →
      (∀ P, IsPrimeLab d P → IsCuspOf L P (τ P) ∧ τ P 1 = ∏ i ∈ Finset.Ico 1 d, ((g : ℂ) ^ i - 1)) ∧
      (∀ P P', IsPrimeLab d P → IsPrimeLab d P' → τ P = τ P' → P = P') := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨τ, h1, h2, -⟩ := hG.green g L d hd
      exact ⟨τ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hd⟩
  choose τ hτ using H
  let Q : (ZMod g)[X] → List ((ZMod g)[X] × Pc g) := fun f =>
    (UniqueFactorizationMonoid.normalizedFactors f).toList.map fun P => (P, ⟨P.natDegree, τ P.natDegree P⟩)
  refine ⟨fun f => hcL ((Q f).map Prod.snd) N, fun hN => ?_⟩
  have hfst : ∀ f, (((Q f).map Prod.fst : List _) : Multiset _) = UniqueFactorizationMonoid.normalizedFactors f := by
    intro f; simp [Q, Function.comp_def]
  have hmemQ : ∀ f, ∀ p ∈ Q f, p.1 ∈ UniqueFactorizationMonoid.normalizedFactors f ∧
      p.2 = ⟨p.1.natDegree, τ p.1.natDegree p.1⟩ := by
    intro f p hp
    simp only [Q, List.mem_map, Multiset.mem_toList] at hp
    obtain ⟨P, hP, rfl⟩ := hp
    exact ⟨hP, rfl⟩
  have hpos : ∀ {P : (ZMod g)[X]} {d}, IsPrimeLab d P → 0 < d := fun h => h.2.2.2 ▸ h.2.1.natDegree_pos
  have hQ : ∀ f ∈ GlobalTheory.BadShare.sqSet g N, ∀ p ∈ Q f, p.2.1 = p.1.natDegree ∧ IsCusp p.2.2 ∧
      p.2.2 1 = ∏ i ∈ Finset.Ico 1 p.2.1, ((g : ℂ) ^ i - 1) ∧ IsPrimeLab p.1.natDegree p.1 := by
    intro f hf p hp
    obtain ⟨h1, h2⟩ := hmemQ f p hp
    have hl := isPrimeLab_of_factor (GlobalTheory.BadShare.mem_sqSet.1 hf).2.2.2 h1
    obtain ⟨⟨-, hc, -⟩, hd⟩ := (hτ _ (hpos hl)).1 p.1 hl
    rw [h2]
    exact ⟨rfl, hc, hd, hl⟩
  have hdeg : ∀ f ∈ GlobalTheory.BadShare.sqSet g N, degL ((Q f).map Prod.snd) = N := by
    intro f hf
    obtain ⟨hm, hn, -, -⟩ := GlobalTheory.BadShare.mem_sqSet.1 hf
    have e1 : degL ((Q f).map Prod.snd) = (((Q f).map Prod.fst).map natDegree).sum := by
      unfold degL
      simp [Q, List.map_map, Function.comp_def]
    rw [e1, ← Multiset.sum_coe, ← Multiset.map_coe, hfst, ← hn]
    conv_rhs => rw [← prod_factors_of_monic hm]
    rw [natDegree_multiset_prod_of_monic _ fun P hP => monic_of_factor hP]
  have hinj : ∀ f ∈ GlobalTheory.BadShare.sqSet g N, ∀ f' ∈ GlobalTheory.BadShare.sqSet g N,
      ∀ p ∈ Q f ++ Q f', ∀ q ∈ Q f ++ Q f', p.2 = q.2 → p.1 = q.1 := by
    intro f hf f' hf' p hp q hq he
    have hp' : ∃ F ∈ GlobalTheory.BadShare.sqSet g N, p ∈ Q F := by
      rcases List.mem_append.1 hp with h | h; exacts [⟨f, hf, h⟩, ⟨f', hf', h⟩]
    have hq' : ∃ F ∈ GlobalTheory.BadShare.sqSet g N, q ∈ Q F := by
      rcases List.mem_append.1 hq with h | h; exacts [⟨f, hf, h⟩, ⟨f', hf', h⟩]
    obtain ⟨F, hF, hpF⟩ := hp'
    obtain ⟨F', hF', hqF⟩ := hq'
    have lp := (hQ F hF p hpF).2.2.2
    have lq := (hQ F' hF' q hqF).2.2.2
    rw [(hmemQ F p hpF).2, (hmemQ F' q hqF).2] at he
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he
    have h3 : HEq (τ p.1.natDegree q.1) (τ q.1.natDegree q.1) := by rw [h1]
    have h4 : τ p.1.natDegree p.1 = τ p.1.natDegree q.1 := eq_of_heq (h2.trans h3.symm)
    exact (hτ _ (hpos lp)).2 p.1 q.1 lp (h1 ▸ lq) h4
  have hnd : ∀ f ∈ GlobalTheory.BadShare.sqSet g N, ((Q f).map Prod.fst).Nodup := by
    intro f hf
    rw [← Multiset.coe_nodup, hfst]
    exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      (GlobalTheory.BadShare.mem_sqSet.1 hf).1.ne_zero).1 (GlobalTheory.BadShare.mem_sqSet.1 hf).2.2.1
  have ψne : (ZMod.stdAddChar (N := g)) ≠ 1 := fun h1 => by
    have h2 : (ZMod.stdAddChar (N := g)) 1 = ZMod.stdAddChar (N := g) 0 := by rw [h1]; simp
    exact one_ne_zero (ZMod.injective_stdAddChar h2)
  refine ⟨fun f hf f' hf' he => ?_, fun f hf => ?_⟩
  · have hc : ∀ p ∈ Q f ++ Q f', IsCusp p.2.2 := fun p hp => by
      rcases List.mem_append.1 hp with h | h
      exacts [(hQ f hf p h).2.1, (hQ f' hf' p h).2.1]
    have := labelsOfEq g (Q f) (Q f') N hc (hinj f hf f' hf') (hnd f hf) (hdeg f hf) (hdeg f' hf') he
    rw [hfst, hfst] at this
    rw [← prod_factors_of_monic (GlobalTheory.BadShare.mem_sqSet.1 hf).1, this,
      prod_factors_of_monic (GlobalTheory.BadShare.mem_sqSet.1 hf').1]
  · have hcL' : ∀ p ∈ (Q f).map Prod.snd, IsCusp p.2 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (hQ f hf q hq).2.1
    have hch : IsChar (hcL ((Q f).map Prod.snd) N) :=
      (GlobalTheory.gl_list_product_perm_char g _ [] N (hdeg f hf).symm fun p hp => by
        obtain ⟨-, ⟨V, -, hV⟩, -⟩ := hcL' p hp; exact ⟨V, hV⟩).1
    have hnd' : ((Q f).map Prod.snd).Nodup := by
      have := hnd f hf
      rw [List.nodup_iff_injective_get] at this ⊢
      intro i j hij
      have hi : i.1 < (Q f).length := by simpa using i.2
      have hj : j.1 < (Q f).length := by simpa using j.2
      have e := hinj f hf f hf ((Q f).get ⟨i, hi⟩) (List.mem_append_left _ (List.get_mem _ _))
        ((Q f).get ⟨j, hj⟩) (List.mem_append_left _ (List.get_mem _ _)) (by simpa using hij)
      have := @this ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using e)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hip := (GlobalTheory.GLq.IpCuspProd.ip_hcL_cusp g _ _ N (hdeg f hf) (hdeg f hf) hcL' hcL').2 hnd'
    obtain ⟨V, hVs, hV⟩ := (GlobalTheory.charDec _ _).2.2.2.1 hch hip
    have hVc : V.character = hcL ((Q f).map Prod.snd) N := funext hV
    refine ⟨V, hVs, hVc, ?_, ?_⟩
    · refine genericOfWh g N hN V _ ψne ?_
      have hw := whHcL g _ ψne ((Q f).map Prod.snd) fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact ⟨(hQ f hf q hq).2.1, (hQ f hf q hq).2.2.1⟩
      rw [hdeg f hf] at hw
      have : (fun x => V.character x) = hcL ((Q f).map Prod.snd) N := hVc
      rw [this, hw]; exact one_ne_zero
    · have hd := degHcL g f (Q f) (fun p hp => ⟨(hQ f hf p hp).1, (hQ f hf p hp).2.2.1⟩) (hfst f)
      rw [hdeg f hf, ← hVc, FDRep.char_one] at hd
      apply Nat.cast_injective (R := ℂ)
      rw [Nat.cast_mul, hd, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : g.Prime).pos)]
      push_cast; rfl
end GlobalTheory.GreenSeries
