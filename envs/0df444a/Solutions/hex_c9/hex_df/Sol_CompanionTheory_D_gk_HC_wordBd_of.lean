-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.wordBd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:47:15.083627+00:00
-- url     : https://prove2.me/submissions/e1beac13-be07-4849-8891-0660d8c44d1a

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Theorems.hex_23.hex_4d.Thm_CompanionTheory_D_gk_HC_unit_bd_A
import Theorems.hex_ae.hex_90.Thm_CompanionTheory_D_gk_HC_entrywise_l1_norm_nonneg
import Theorems.hex_06.hex_0c.Thm_CompanionTheory_D_gk_HC_smE_mem_of_compact_A
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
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
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hC : CasScal) : WordBd := by
  intro n ε H _ _ _ σ hσ hI v hv
  obtain ⟨c, hc⟩ := hC n ε H σ hσ hI
  have hσ' : ReciprocityTheory.ChartRestriction.DS.IsURepOn (ReciprocityTheory.ChartRestriction.DS.UJset ε) σ := hσ
  have hD := isDerivedOn_smE hσ'
  have hGl : IsGlRep (smE ε σ) := hD.glRep
  have hIU : IsInfUnitary ε (smE ε σ) := isInfUnitary_of_isDerivedOn hσ' hD
  obtain ⟨S, hSf, hvS, hSK⟩ := hv
  have := hSf
  let V : Submodule ℂ (smD ε σ) := S.comap (smD ε σ).subtype
  have hVf : FiniteDimensional ℂ V := by
    have hle : V.map (smD ε σ).subtype ≤ S := Submodule.map_comap_le _ _
    have : FiniteDimensional ℂ (V.map (smD ε σ).subtype) := Submodule.finiteDimensional_of_le hle
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective _ (smD ε σ).injective_subtype V).symm
  have hVK : IsKStableSub ε (smE ε σ) V := fun a b hab x hx =>
    smE_mem_of_compact_A hσ hSK hab x hx
  obtain ⟨D, hD0, hDb⟩ := unit_bd_A hGl hIU hVf hVK hc
  have step : ∀ (k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (x : smD ε σ), x ∈ layer ε (smE ε σ) V k →
      actM (smE ε σ) X x ∈ layer ε (smE ε σ) V (k + 1) ∧
        ‖actM (smE ε σ) X x‖ ≤ l1 X * (D * (k + 1)) * ‖x‖ := by
    intro k X x hx
    have hab := fun a b => hDb k x hx a b
    have hexp : actM (smE ε σ) X x = ∑ a, ∑ b, X a b • smE ε σ a b x := by
      simp only [actM, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [hexp]
    constructor
    · exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (hab a b).1
    · calc ‖∑ a, ∑ b, X a b • smE ε σ a b x‖ ≤ ∑ a, ∑ b, ‖X a b • smE ε σ a b x‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
        _ ≤ ∑ a, ∑ b, ‖X a b‖ * (D * (k + 1) * ‖x‖) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left (hab a b).2 (norm_nonneg _)
        _ = (∑ a, ∑ b, ‖X a b‖) * (D * (k + 1) * ‖x‖) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
        _ = l1 X * (D * (k + 1)) * ‖x‖ := by
            unfold l1
            ring
  have h0 : v ∈ layer ε (smE ε σ) V 0 := by
    unfold layer
    exact hvS
  have hp : ∀ W : List (Matrix (Fin n) (Fin n) ℂ), 0 ≤ (W.map l1).prod := fun W =>
    List.prod_nonneg fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact entrywise_l1_norm_nonneg x
  have key : ∀ W : List (Matrix (Fin n) (Fin n) ℂ), wd ε σ W v ∈ layer ε (smE ε σ) V W.length ∧
      ‖wd ε σ W v‖ ≤ D ^ W.length * W.length.factorial * (W.map l1).prod * ‖v‖ := by
    intro W
    induction W with
    | nil =>
      refine ⟨h0, ?_⟩
      simp [wd]
    | cons X W ih =>
      have hw : wd ε σ (X :: W) v = actM (smE ε σ) X (wd ε σ W v) := rfl
      rw [hw]
      obtain ⟨h1, h2⟩ := step W.length X _ ih.1
      refine ⟨h1, h2.trans ?_⟩
      have hl := entrywise_l1_norm_nonneg X
      calc l1 X * (D * (W.length + 1)) * ‖wd ε σ W v‖
          ≤ l1 X * (D * (W.length + 1)) *
              (D ^ W.length * W.length.factorial * (W.map l1).prod * ‖v‖) :=
            mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hl (mul_nonneg hD0.le (by positivity)))
        _ = D ^ (X :: W).length * ((X :: W).length.factorial : ℝ) * ((X :: W).map l1).prod * ‖v‖ := by
            simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.factorial_succ]
            push_cast
            ring
  refine ⟨max D (max ‖v‖ 1), lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun W => ?_⟩
  have hDC : D ≤ max D (max ‖v‖ 1) := le_max_left _ _
  have hvC : ‖v‖ ≤ max D (max ‖v‖ 1) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1 : D ^ W.length ≤ (max D (max ‖v‖ 1)) ^ W.length := pow_le_pow_left₀ hD0.le hDC _
  have hf : (0 : ℝ) ≤ W.length.factorial := by positivity
  have h2 : D ^ W.length * W.length.factorial * (W.map l1).prod ≤
      (max D (max ‖v‖ 1)) ^ W.length * W.length.factorial * (W.map l1).prod :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hf) (hp W)
  calc ‖((wd ε σ W v : smD ε σ) : H)‖ = ‖wd ε σ W v‖ := rfl
    _ ≤ D ^ W.length * W.length.factorial * (W.map l1).prod * ‖v‖ := (key W).2
    _ ≤ (max D (max ‖v‖ 1)) ^ W.length * W.length.factorial * (W.map l1).prod * max D (max ‖v‖ 1) :=
        mul_le_mul h2 hvC (norm_nonneg _)
          (mul_nonneg (mul_nonneg (pow_nonneg (hD0.le.trans hDC) _) hf) (hp W))
    _ = (max D (max ‖v‖ 1)) ^ (W.length + 1) * W.length.factorial * (W.map l1).prod := by ring
end CompanionTheory.D.gk.HC
