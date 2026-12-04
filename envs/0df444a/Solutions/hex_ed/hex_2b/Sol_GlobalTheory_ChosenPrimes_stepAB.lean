-- Prove2me | solution 1 for GlobalTheory.ChosenPrimes.stepAB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:51:35.28749+00:00
-- url     : https://prove2.me/submissions/8ece4617-1cd6-45d2-86f1-200c5862cd02

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
import Theorems.hex_cb.hex_68.Thm_GlobalTheory_ChosenPrimes_normal_rootFix
import Theorems.hex_97.hex_d5.Thm_GlobalTheory_ChosenPrimes_isOpen_rootFix
import Theorems.hex_9c.hex_de.Thm_GlobalTheory_ChosenPrimes_ine_le_rootFix
import Theorems.hex_6e.hex_fe.Thm_GlobalTheory_ChosenPrimes_norm_mod
import Theorems.hex_b3.hex_fa.Thm_GlobalTheory_ChosenPrimes_dec_le
import Theorems.hex_af.hex_6f.Thm_GlobalTheory_ChosenPrimes_finite_ram
import Theorems.hex_39.hex_76.Thm_GlobalTheory_ChosenPrimes_finite_mem
import Theorems.hex_88.hex_01.Thm_GlobalTheory_ChosenPrimes_exists_values
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_ChosenPrimes_exists_picks
import Theorems.hex_46.hex_85.Thm_GlobalTheory_ChosenPrimes_not_mem_of_pD
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_7b.Thm_GlobalTheory_FrobDense_exists_finite_split
import Theorems.hex_83.hex_70.Thm_GlobalTheory_InertiaAlmostAll_finite_mem
import Theorems.hex_d7.hex_93.Thm_GlobalTheory_TwistDet_normV_conj
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_TwistDet_over_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified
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
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory.TwistDet
open scoped Pointwise
open GlobalTheory GlobalTheory.ChosenPrimes
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
variable (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw)
namespace GlobalTheory.ChosenPrimes
theorem _root_.solution : Cheb → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw),
    StepAB X i := by
  intro hC D N X i
  unfold StepAB
  intro M hM H S d hAdm z hz U hUo hUn A R h hh
  have hl := (X.lPrime i).out
  have hn1 : 1 < 2 * X.l i ^ M := by
    have : 1 ≤ X.l i ^ M := Nat.one_le_pow _ _ hl.pos
    omega
  have hn0 : 2 * X.l i ^ M ≠ 0 := by omega
  obtain ⟨hHo, hHn, hpDH, hgood⟩ := hAdm
  have := hUn
  have := hHn
  have := normal_rootFix (F := D.host.E) (Ω := N.Om) (2 * X.l i ^ M)

  let W : Subgroup (GE N) := U ⊓ H ⊓ rootFix D.host.E N.Om (2 * X.l i ^ M)
  have hWo : IsOpen (W : Set (GE N)) := (hUo.inter hHo).inter (isOpen_rootFix hn0)
  have hWn : W.Normal := inferInstance

  obtain ⟨A0, hA0f, hA0⟩ := GlobalTheory.FrobDense.exists_finite_split D.host
  have hram := (GlobalTheory.absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified D.host.E).2
  let T : Set (PlE D.host) := ↑A ∪ ↑S ∪ ↑(X.S0 i) ∪ A0 ∪ {v | v.asIdeal.ramificationIdx ℤ ≠ 1} ∪
    {v | ∃ B : ValuationSubring N.Om, IsPlaceOver B v ∧ ¬ Ine (F := D.host.E) B ≤ U} ∪
    {v | ∃ B : ValuationSubring N.Om, IsPlaceOver B v ∧ ¬ Ine (F := D.host.E) B ≤ H} ∪
    {v | ((2 * X.l i ^ M : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal}
  have hT : T.Finite :=
    ((((((A.finite_toSet.union S.finite_toSet).union (X.S0 i).finite_toSet).union hA0f).union hram).union
      (finite_ram hUo)).union (finite_ram hHo)).union (finite_mem hn0)
  have hTmem : ∀ w, w ∉ T → w ∉ A ∧ w ∉ S ∧ w ∉ X.S0 i ∧ w ∉ A0 ∧ w.asIdeal.ramificationIdx ℤ = 1 ∧
      (∀ B : ValuationSubring N.Om, IsPlaceOver B w → Ine (F := D.host.E) B ≤ U) ∧
      (∀ B : ValuationSubring N.Om, IsPlaceOver B w → Ine (F := D.host.E) B ≤ H) ∧
      ((2 * X.l i ^ M : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal := by
    intro w hw
    simp only [T, Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_exists, not_and,
      not_not] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hw
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

  have hgoodP : ∀ P : PlE D.host, (∀ w, Over P w → w ∉ T ∧ w.asIdeal.inertiaDeg ℤ = 1) →
      (∀ σ : GE N, IsFrob (N.plOm.1 P) (normV P) σ → σ ∈ H ⊓ rootFix D.host.E N.Om (2 * X.l i ^ M)) →
      (∀ w, Over P w → IsSplitPl D.host w ∧ w.asIdeal.inertiaDeg ℤ = 1 ∧ Formalism.BasicNotions.eWL D.host.E w = 1 ∧
        w ∉ X.S0 i ∧ w ∉ A ∧ normV w % (2 * X.l i ^ M) = 1) ∧ GoodChar X i M P (d P) ∧
      (∀ w, Over P w → ∀ B : ValuationSubring N.Om, IsPlaceOver B w → Ine (F := D.host.E) B ≤ U) ∧
      (∀ B : ValuationSubring N.Om, IsPlaceOver B P → Ine (F := D.host.E) B ≤ W) := by
    intro P hP hfr
    have hPT := hTmem P (hP P (Or.inl rfl)).1
    obtain ⟨σ, hσ⟩ := ReciprocityTheory.Gal.exists_isFrob (N.plOm.2 P)
    have hσW := hfr σ hσ
    have hnorm : normV P % (2 * X.l i ^ M) = 1 := norm_mod (N.plOm.2 P) hn1 hPT.2.2.2.2.2.2.2 hσ hσW.2
    have hdec : DecV N P ≤ H := dec_le (N.plOm.2 P) hHo (hPT.2.2.2.2.2.2.1 _ (N.plOm.2 P)) hσ hσW.1
    refine ⟨fun w hw => ?_, hgood P hPT.2.1 ?_ hdec,
      fun w hw B hB => (hTmem w (hP w hw).1).2.2.2.2.2.1 B hB, fun B hB => ?_⟩
    · have hwT := hTmem w (hP w hw).1
      have hdeg := (hP w hw).2
      refine ⟨hA0 w hwT.2.2.2.1 hdeg, hdeg, hwT.2.2.2.2.1, hwT.2.2.1, hwT.1, ?_⟩
      rcases hw with rfl | hw
      · exact hnorm
      · rw [GlobalTheory.TwistDet.normV_conj hw]; exact hnorm
    · exact hA0 P hPT.2.2.2.1 (hP P (Or.inl rfl)).2
    · exact le_inf (le_inf (hPT.2.2.2.2.2.1 B hB) (hPT.2.2.2.2.2.2.1 B hB))
        (ine_le_rootFix hB hn0 hPT.2.2.2.2.2.2.2)
  have hconjmem : ∀ (K : Subgroup (GE N)), K.Normal → ∀ σ k g : GE N, k * σ * k⁻¹ * g⁻¹ ∈ K → g ∈ K → σ ∈ K := by
    intro K hK σ k g h1 h2
    have h3 : k * σ * k⁻¹ ∈ K := by simpa using K.mul_mem h1 h2
    have h4 := hK.conj_mem _ h3 k⁻¹
    simpa [mul_assoc] using h4

  have hzHR : z ∈ H ⊓ rootFix D.host.E N.Om (2 * X.l i ^ M) := by
    obtain ⟨v, hv, B, hB, hzB, -, -⟩ := hz
    exact ⟨hpDH v hv B hB hzB, ine_le_rootFix hB hn0 (not_mem_of_pD X i hv M) hzB⟩
  obtain ⟨P1, hP1, hP1d⟩ := exists_picks hC hWo hWn (fun _ : Fin R => z) hT
  have hP1good := fun a => hgoodP (P1 a) (hP1 a).1 (fun σ hσ => by
    obtain ⟨k, hk⟩ := (hP1 a).2 σ hσ
    exact hconjmem _ inferInstance σ k z ⟨hk.1.2, hk.2⟩ hzHR)

  have hsurj : ∀ (b : Fin R) (c : Multiplicative (ZMod (X.l i ^ M))),
      ∃ γ ∈ W, d (P1 b) γ = c ∧ ∀ b', b' ≠ b → d (P1 b') γ = 1 := by
    intro b c
    obtain ⟨-, hgc, -, hB⟩ := hP1good b
    obtain ⟨γ, hγI, hγc⟩ := hgc.2.2.2.2 (P1 b) (Or.inl rfl) (N.plOm.1 (P1 b)) (N.plOm.2 (P1 b)) c
    refine ⟨γ, hB _ (N.plOm.2 (P1 b)) hγI, hγc, fun b' hb' => ?_⟩
    obtain ⟨-, hgc', -, -⟩ := hP1good b'
    exact hgc'.2.2.2.1 (P1 b) (fun hov => hb' (hP1d b' b hov)) (N.plOm.1 (P1 b)) (N.plOm.2 (P1 b)) γ hγI
  choose ε hεW hε using fun a : Fin R => exists_values W (fun b => d (P1 b)) hsurj
    (fun b => Multiplicative.ofAdd (if a = b then (1 : ZMod (X.l i ^ M)) else 0) * (d (P1 b) (h a))⁻¹)
  let γ : Fin R → GE N := fun a => h a * ε a
  have hγd : ∀ a b, d (P1 b) (γ a) = Multiplicative.ofAdd (if a = b then (1 : ZMod (X.l i ^ M)) else 0) := by
    intro a b
    have h1 := hε a b
    simp only [γ]
    rw [map_mul, h1, mul_comm _ (d (P1 b) (h a))⁻¹, mul_inv_cancel_left]
  have hγHR : ∀ a, γ a ∈ H ⊓ rootFix D.host.E N.Om (2 * X.l i ^ M) := fun a =>
    (H ⊓ rootFix D.host.E N.Om (2 * X.l i ^ M)).mul_mem ⟨(hh a).1, (hh a).2⟩ ⟨(hεW a).1.2, (hεW a).2⟩

  let V2 : Subgroup (GE N) := W ⊓ ⨅ b, (d (P1 b)).ker
  have hV2o : IsOpen (V2 : Set (GE N)) := by
    have : IsOpen (⋂ b, ((d (P1 b)).ker : Set (GE N))) :=
      isOpen_iInter_of_finite (fun b => (hP1good b).2.1.1)
    show IsOpen ((W : Set (GE N)) ∩ ((⨅ b, (d (P1 b)).ker : Subgroup (GE N)) : Set (GE N)))
    rw [Subgroup.coe_iInf]
    exact hWo.inter this
  have hV2n : V2.Normal := by
    have : (⨅ b, (d (P1 b)).ker).Normal := Subgroup.normal_iInf_normal (fun b => inferInstance)
    infer_instance
  obtain ⟨P2, hP2, hP2d⟩ := exists_picks hC hV2o hV2n γ (hT.union (Set.finite_range P1))
  have hP2good := fun a => hgoodP (P2 a)
    (fun w hw => ⟨fun h' => ((hP2 a).1 w hw).1 (Or.inl h'), ((hP2 a).1 w hw).2⟩)
    (fun σ hσ => by
      obtain ⟨k, hk⟩ := (hP2 a).2 σ hσ
      exact hconjmem _ inferInstance σ k (γ a) ⟨hk.1.1.2, hk.1.2⟩ (hγHR a))
  have hall : ∀ q, (∀ w, Over (Sum.elim P1 P2 q) w → IsSplitPl D.host w ∧ w.asIdeal.inertiaDeg ℤ = 1 ∧
      Formalism.BasicNotions.eWL D.host.E w = 1 ∧ w ∉ X.S0 i ∧ w ∉ A ∧ normV w % (2 * X.l i ^ M) = 1) ∧
      GoodChar X i M (Sum.elim P1 P2 q) (d (Sum.elim P1 P2 q)) ∧
      (∀ w, Over (Sum.elim P1 P2 q) w → ∀ B : ValuationSubring N.Om, IsPlaceOver B w →
        Ine (F := D.host.E) B ≤ U) := by
    rintro (a | a)
    · exact ⟨(hP1good a).1, (hP1good a).2.1, (hP1good a).2.2.1⟩
    · exact ⟨(hP2good a).1, (hP2good a).2.1, (hP2good a).2.2.1⟩
  have hpair : ∀ q q' : Fin R ⊕ Fin R, Over (Sum.elim P1 P2 q) (Sum.elim P1 P2 q') → q = q' := by
    rintro (a | a) (b | b) hov
    · exact congrArg Sum.inl (hP1d a b hov)
    · exact absurd (Or.inr ⟨a, rfl⟩) ((hP2 b).1 (P1 a) (GlobalTheory.TwistDet.over_symm hov)).1
    · exact absurd (Or.inr ⟨b, rfl⟩) ((hP2 a).1 (P1 b) hov).1
    · exact congrArg Sum.inr (hP2d a b hov)
  have hsteps2 : ∀ a b (σ : GE N), IsFrob (N.plOm.1 (P2 a)) (normV (P2 a)) σ →
      d (P1 b) σ = Multiplicative.ofAdd (if a = b then (1 : ZMod (X.l i ^ M)) else 0) := by
    intro a b σ hσ
    obtain ⟨k, hk⟩ := (hP2 a).2 σ hσ
    have hker : d (P1 b) (k * σ * k⁻¹ * (γ a)⁻¹) = 1 := (Subgroup.mem_iInf.mp hk.2) b
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_comm (d (P1 b) k),
      mul_assoc, mul_inv_cancel, mul_one] at hker
    rw [hker, hγd]
  refine ⟨Sum.elim P1 P2, And.intro (fun q => (hall q).1) (And.intro hpair (fun q => (hall q).2.1)),
    And.intro (fun a σ hσ => ?_) (fun a b σ hσ => hsteps2 a b σ hσ), fun q w hw B hB => (hall q).2.2 w hw B hB,
    fun a => ?_⟩
  · obtain ⟨k, hk⟩ := (hP1 a).2 σ hσ
    exact ⟨k, hk.1.1⟩
  · obtain ⟨σ, hσ⟩ := ReciprocityTheory.Gal.exists_isFrob (N.plOm.2 (P2 a))
    obtain ⟨k, hk⟩ := (hP2 a).2 σ hσ
    refine ⟨σ, k, hσ, ?_⟩
    have h1 : k * σ * k⁻¹ * (γ a)⁻¹ ∈ U := hk.1.1.1
    have h2 : h a * ε a * (h a)⁻¹ ∈ U := hUn.conj_mem _ (hεW a).1.1 (h a)
    convert U.mul_mem h1 h2 using 1
    simp only [γ]
    group
end GlobalTheory.ChosenPrimes
