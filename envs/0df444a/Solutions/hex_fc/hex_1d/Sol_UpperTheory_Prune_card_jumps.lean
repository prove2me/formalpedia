-- Prove2me | solution 1 for UpperTheory.Prune.card_jumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:05:54.781905+00:00
-- url     : https://prove2.me/submissions/d957e827-46a3-4f0e-bc4a-c9007f7e2c37

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOverPrime
import Definitions.hex_fe.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVOfNotJump
import Definitions.hex_6e.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_IsEquivAdicAbvNormAbv
import Definitions.hex_18.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_NormLeOneOfInteger
import Definitions.hex_db.hex_31.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_CardJumps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e2.hex_b0.Thm_Formalism_L2_Host_ValLL0_toLL
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_5b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fildR_hi
import Theorems.hex_55.hex_94.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fildR_lo
import Theorems.hex_35.hex_ba.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_multV_of_not_jump
import Theorems.hex_98.hex_f7.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_sum_multV
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_30.hex_34.Thm_GlobalTheory_CompactRepField_exists_finExt_entries_mem
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_df.hex_dd.Thm_GlobalTheory_Per_Components_components_finrank
import Theorems.hex_70.hex_26.Thm_GlobalTheory_PlaceBridge_adjoin_range_subset_closure
import Theorems.hex_9b.hex_f4.Thm_GlobalTheory_PlaceBridge_exists_embedding
import Theorems.hex_46.hex_52.Thm_GlobalTheory_PlaceBridge_exists_mulEquiv
import Theorems.hex_9f.hex_70.Thm_GlobalTheory_PlaceBridge_finiteDimensional_adjoin_range
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_01.hex_27.Thm_GlobalTheory_ValConjClosure_exists_conj_of_isGalois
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
import Theorems.hex_04.hex_ad.Thm_PI_CompDegEF_isEquiv_adicAbv_normAbv
import Theorems.hex_98.hex_67.Thm_PI_CompDegEF_normAbv_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Module GlobalTheory.HeightCounting
private theorem cj_norm_eq {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [NumberField E]
    (τ φ : E →+* Om l) (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ placesOver E l)
    (hτ : ∀ x : 𝓞 E, ‖τ (x : E)‖ < 1 ↔ x ∈ w.asIdeal) (hφ : ∀ x : 𝓞 E, ‖φ (x : E)‖ < 1 ↔ x ∈ w.asIdeal)
    (x : E) : ‖τ x‖ ≤ 1 ↔ ‖φ x‖ ≤ 1 := by
  have e1 := PI.CompDegEF.isEquiv_adicAbv_normAbv τ w hw
    (fun x => ⟨PI.CompDegEF.norm_le_one_of_integer τ x, hτ x⟩)
  have e2 := PI.CompDegEF.isEquiv_adicAbv_normAbv φ w hw
    (fun x => ⟨PI.CompDegEF.norm_le_one_of_integer φ x, hφ x⟩)
  have := (e1.symm.trans e2).le_one_iff (x := x)
  simpa only [PI.CompDegEF.normAbv_apply] using this
private theorem cj_embedding {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (τ : E →+* Om l) (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ placesOver E l)
    (hτ : ∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖τ (x : E)‖ < 1) (A : ValuationSubring Ω) (hA : IsPlaceOver A w) :
    ∃ j : Ω →+* Om l, (∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) ∧ ∀ x : E, j (algebraMap E Ω x) = τ x := by
  obtain ⟨j₁, hj₁⟩ := GlobalTheory.PlaceBridge.exists_embedding (l := l) E Ω w A hw hA
  have hlt : ∀ y : Ω, A.valuation y < 1 ↔ ‖j₁ y‖ < 1 := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · have h0 : 0 < ‖j₁ y‖ := norm_pos_iff.2 ((map_ne_zero j₁).2 hy)
      have hv : 0 < A.valuation y := zero_lt_iff.2 ((map_ne_zero _).2 hy)
      rw [← not_le, ← not_le, ← inv_le_one₀ hv, ← inv_le_one₀ h0, ← map_inv₀, ← norm_inv, ← map_inv₀,
        A.valuation_le_one_iff, hj₁]
  have hn := cj_norm_eq τ (j₁.comp (algebraMap E Ω)) w hw (fun x => (hτ x).symm)
    (fun x => (hlt _).symm.trans (hA x))
  letI : Algebra E (Om l) := τ.toAlgebra
  haveI : Algebra.IsAlgebraic E Ω := IsAlgClosure.isAlgebraic
  haveI : IsGalois E Ω := IsAlgClosure.isGalois E Ω
  let j₀ : Ω →ₐ[E] Om l := IsAlgClosed.lift
  let B : ValuationSubring Ω := ((Valued.v : Valuation (PadicAlgCl l) NNReal).comap j₀.toRingHom).valuationSubring
  have hB : ∀ y, y ∈ B ↔ ‖j₀ y‖ ≤ 1 := fun y => by
    change Valued.v (j₀ y) ≤ 1 ↔ _
    rw [PadicAlgCl.valuation_def]
    exact Iff.rfl
  obtain ⟨σ, hσ⟩ := GlobalTheory.ValConjClosure.exists_conj_of_isGalois (F := E) A B (fun a => by
    rw [hB, hj₁, j₀.commutes]
    exact (hn a).symm)
  refine ⟨j₀.toRingHom.comp σ.toAlgHom.toRingHom, fun x => ((hσ x).symm.trans (hB _)), fun x => ?_⟩
  change j₀ (σ (algebraMap E Ω x)) = _
  rw [σ.commutes, j₀.commutes]
  rfl
private theorem cj_bridge {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} (j : Ω →+* Om l) (hj : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) :
    ∃ (L : FinExt l) (Bw : LocBridge l E Ω (Dec (F := E) A) ↥(OL L)), Bw.j = j ∧ Bw.Kw.1 ≤ Bw.LL.1 ∧
      ∀ x : ↥(OL L), ((x : ↥L.1) : Om l) = ((Bw.toLL x : ↥Bw.LL.1) : Om l) := by
  let K : FinExt l := ⟨IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x)),
    GlobalTheory.PlaceBridge.finiteDimensional_adjoin_range (j.comp (algebraMap E Ω))⟩
  have := K.2
  obtain ⟨e, he, he', hec⟩ := GlobalTheory.PlaceBridge.exists_mulEquiv (E := E) hj K rfl
  exact ⟨⟨IntermediateField.normalClosure ℚ_[l] K.1 (PadicAlgCl l), inferInstance⟩,
    { Kw := K
      j := j
      j_E := fun x => IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
      j_dense := GlobalTheory.PlaceBridge.adjoin_range_subset_closure (j.comp (algebraMap E Ω))
      e := e
      e_cont := he
      e_symm_cont := he'
      e_comm := hec
      LL := ⟨IntermediateField.normalClosure ℚ_[l] K.1 (PadicAlgCl l), inferInstance⟩
      LL_split := fun τ x => AlgHom.fieldRange_le_normalClosure τ ⟨x, rfl⟩
      eO := RingEquiv.refl _
      eO_alg := fun _ => rfl
      eO_cont := continuous_id
      eO_symm_cont := continuous_id }, rfl,
    fun x hx => AlgHom.fieldRange_le_normalClosure K.1.val ⟨⟨x, hx⟩, rfl⟩, fun _ => rfl⟩
private theorem cj_model {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] {a : ℕ} (r : G E Ω →* GL (Fin a) (Om l))
    (hr : Continuous fun g => (r g : Matrix (Fin a) (Fin a) (Om l))) (L₀ : FinExt l) :
    ∃ (L : FinExt l) (_ : L₀.1 ≤ L.1) (ρ : G E Ω →* GL (Fin a) ↥L.1),
      Continuous (fun g => (ρ g : Matrix (Fin a) (Fin a) ↥L.1)) ∧ mapRep (algebraMap ↥L.1 (Om l)) ρ = r := by
  obtain ⟨L, hL, h⟩ := GlobalTheory.CompactRepField.exists_finExt_entries_mem l (G E Ω) a r hr L₀
  let m : G E Ω →* Matrix (Fin a) (Fin a) ↥L.1 :=
    { toFun := fun g => Matrix.of fun i j => ⟨_, h g i j⟩
      map_one' := by
        ext i j
        simp only [Matrix.of_apply, map_one, Units.val_one, Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' := fun g g' => by
        ext i j
        simp [Matrix.mul_apply] }
  refine ⟨L, hL, m.toHomUnits, ?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    exact continuous_induced_rng.2 (hr.matrix_elem i j)
  · refine MonoidHom.ext fun g => Units.ext ?_
    ext i j
    rfl
private theorem cj_count {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K L : FinExt l) {V : Type} [AddCommGroup V]
    [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V] (ρ : Representation ↥L.1 ↥(GK K) V)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥L.1) [FiniteDimensional ↥L.1 ↥(DdRE (P.PD K) ρ τ)] (J : Multiset ℤ)
    (hJ : ∀ n : ℤ, (J.count n : ℤ) = multV (P.PD K) ρ τ n) :
    Multiset.card J = finrank ↥L.1 ↥(DdRE (P.PD K) ρ τ) := by
  obtain ⟨lo, hlo⟩ := Pv.LocalLengthBound.rk_fildR_lo (P.PD K) ρ τ
  obtain ⟨hi, hhi⟩ := Pv.LocalLengthBound.rk_fildR_hi (P.PD K) ρ τ
  have hs := Pv.LocalLengthBound.rk_sum_multV (P.PD K) ρ τ (lo) (max (lo + 1) hi) (by omega)
  rw [hlo lo le_rfl, hhi _ (le_max_right _ _), finrank_bot, Nat.cast_zero, sub_zero] at hs
  have hsub : J.toFinset ⊆ Finset.Ico lo (max (lo + 1) hi) := by
    intro n hn
    by_contra hc
    have h0 : multV (P.PD K) ρ τ n = 0 := by
      refine Pv.LocalLengthBound.rk_multV_of_not_jump (P.PD K) ρ τ n ?_
      unfold IsJumpV
      rw [Finset.mem_Ico] at hc
      rcases lt_or_ge n lo with h | h
      · rw [hlo n h.le, hlo (n + 1) (by omega)]; simp
      · rw [hhi n (by omega), hhi (n + 1) (by omega)]; simp
    rw [← hJ, Nat.cast_eq_zero, Multiset.count_eq_zero] at h0
    exact h0 (Multiset.mem_toFinset.1 hn)
  apply Nat.cast_injective (R := ℤ)
  rw [← hs, ← Multiset.sum_count_eq_card (fun n hn => hsub (Multiset.mem_toFinset.2 hn)), Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ => hJ n
end

set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Module GlobalTheory.HeightCounting
set_option maxHeartbeats 1000000
namespace UpperTheory.Prune
theorem _root_.solution :
    ∀ (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (Wd : WDSide D T) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ)
        (r : G D.host.E D.nd.Om →* GL (Fin a) (Qbar l)) (τ : D.host.E →+* Qbar l) (w : PlE D.host)
        (hr : Continuous fun g => ((r g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)))
        (hτ : ∀ x : 𝓞 D.host.E, x ∈ w.asIdeal ↔ ‖τ (x : D.host.E)‖ < 1) (hd : Wd.IsdRW l ι r w),
        Multiset.card (Wd.jumpsW l ι r τ) = a := by
  intro D T Wd l _ ι a r τ w hr hτ hd
  have hw : w ∈ placesOver D.host.E l := by
    refine (hτ _).2 ?_
    simpa using PI.CompDegEF.norm_natCast_lt_one l
  obtain ⟨j, hj, hjτ⟩ := cj_embedding (Ω := D.nd.Om) τ w hw hτ (D.nd.plOm.1 w) (D.nd.plOm.2 w)
  obtain ⟨L₀, Bw, hBj, hK, hto⟩ := cj_bridge (E := D.host.E) j hj
  obtain ⟨L, hL, ρ, hρc, hρ⟩ := cj_model r hr Bw.LL
  have hcl := (Wd.loc l ι w hw _ Bw (fun x => by rw [hBj]; exact hj x)
    (L₀.1.val.toRingHom.comp (OL L₀).val.toRingHom) hto).2 L hL a ρ hρc
  rw [hρ] at hcl
  have hdR := hcl.2.1.1 hd
  let τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L.1 := IntermediateField.inclusion (hK.trans hL)
  have hJ := (hcl.2.2.2 τ τ' (fun x => by
    change τ x = Bw.j _
    rw [hBj, hjτ])).2 hdR
  obtain ⟨hfin, -, hdim⟩ := (GlobalTheory.Per.Components.components_finrank l (D.loc l) (D.locA l) (D.locT l) Bw.Kw L
    (Fin a → ↥L.1) (Bw.repE L (ρ.comp (Dec (F := D.host.E) (D.nd.plOm.1 w)).subtype))).1 τ'
  rw [cj_count (D.loc l) Bw.Kw L _ τ' _ hJ, hdim, Module.finrank_fin_fun]
  unfold IsDR
  rw [Module.finrank_fin_fun]
  exact hdR
end UpperTheory.Prune
