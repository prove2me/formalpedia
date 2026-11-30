-- Prove2me | solution 1 for GlobalTheory.FlagMeas.type_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:08:47.608078+00:00
-- url     : https://prove2.me/submissions/7d5ba64f-8309-4cf5-88df-95d6f0580b82

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_df.hex_40.Thm_GlobalTheory_FlagMeas_countable_fg
import Theorems.hex_65.hex_bd.Thm_GlobalTheory_FlagMeas_isSat_indep
import Theorems.hex_21.hex_b5.Thm_GlobalTheory_FlagMeas_measurable_sizeQ
import Theorems.hex_5c.hex_29.Thm_GlobalTheory_FlagMeas_lam_fg
import Theorems.hex_73.hex_f7.Thm_GlobalTheory_FlagMeas_measurableSet_hasFlag
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_FlagMeas_flag_sat
import Theorems.hex_97.hex_d2.Thm_GlobalTheory_FlagMeas_flag_unique
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d5.hex_91.Thm_Formalism_HN_satBasic_zl_mono
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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


section
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
namespace GlobalTheory.FlagMeas
private theorem isSat_of_le_of_le (I : AutInst) (x : I.GA) {L A B : Submodule (𝓞 I.E) (Fin I.n → I.E)}
    (h : IsSat (rho I x) L B) (hBA : B ≤ A) (hAL : A ≤ L) : IsSat (rho I x) A B := by
  obtain ⟨-, -, h3⟩ := h
  exact ⟨hBA, Formalism.HN.satBasic_zl_mono (rho I x) hBA,
    fun z hz hs => h3 z (Formalism.HN.satBasic_zl_mono (rho I x) hAL hz) hs⟩
end GlobalTheory.FlagMeas
end
end

set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution : ∀ (I : AutInst) (a : ℕ) (j : Fin a → ℕ), ∃ s : I.GA → Fin a → ℝ, Measurable s ∧
    MeasurableSet {x : I.GA | ∃ τ, HasType I x j τ} ∧ ∀ x τ, HasType I x j τ → s x = τ := by
  intro I a j
  classical
  have : Countable ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG} := (countable_fg I).to_subtype
  let sz : (Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) → I.GA → Fin a → ℝ :=
    fun S x i => sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc)
  let P : (Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) → I.GA → Prop :=
    fun S x => HasFlag I x S (sz S x) ∧ ∀ i, rkK (S i.succ) = rkK (S i.castSucc) + j i
  have fgOf : ∀ {x : I.GA} {S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)} {τ : Fin a → ℝ},
      HasFlag I x S τ → ∀ i, (S i).FG := fun hf i =>
    Submodule.FG.of_le (lam_fg I _) (flag_sat I _ hf i).1
  have hPm : ∀ S, MeasurableSet {x | P S x} ∧ ∀ B : Set (Fin a → ℝ), MeasurableSet B →
      MeasurableSet ({x | P S x} ∩ sz S ⁻¹' B) := by
    intro S
    by_cases hex : ∃ x0, P S x0
    · obtain ⟨x0, hf0, -⟩ := hex
      have hSm : StrictMono S := by
        obtain ⟨-, hm, -⟩ := (id hf0 : HasFlag I x0 S (sz S x0))
        exact hm
      have hsat : ∀ i : Fin a, ∀ x, IsSat (rho I x) (S i.succ) (S i.castSucc) := fun i x =>
        isSat_indep I x0 x (S i.succ) (S i.castSucc) (fgOf hf0 i.succ)
          (isSat_of_le_of_le I x0 (flag_sat I x0 hf0 i.castSucc)
            (hSm.monotone (show i.castSucc ≤ i.succ from Fin.castSucc_lt_succ.le)) (flag_sat I x0 hf0 i.succ).1)
      have hsm : ∀ i : Fin a, Measurable fun x : I.GA => sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) :=
        fun i => measurable_sizeQ I _ _ (fgOf hf0 i.succ) (hsat i) (hSm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
      have hszm : Measurable (sz S) := measurable_pi_lambda _ hsm
      have hm1 : MeasurableSet {x | P S x} :=
        (measurableSet_hasFlag I S hsm).inter (MeasurableSet.const _)
      exact ⟨hm1, fun B hB => hm1.inter (hszm hB)⟩
    · have e : {x | P S x} = ∅ := by
        ext x
        exact ⟨fun hx => (hex ⟨x, hx⟩).elim, fun hx => hx.elim⟩
      refine ⟨by rw [e]; exact MeasurableSet.empty, fun B _ => by rw [e, Set.empty_inter]; exact MeasurableSet.empty⟩
  have hTyp : ∀ x τ, HasType I x j τ → ∃ S' : Fin (a + 1) → ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG},
      P (fun i => (S' i).1) x ∧ sz (fun i => (S' i).1) x = τ := by
    rintro x τ ⟨S, hf, hr⟩
    have hτ : sz S x = τ := by
      obtain ⟨-, -, -, -, h1, -⟩ := (id hf : HasFlag I x S τ)
      funext i
      exact (h1 i).2.2.2
    refine ⟨fun i => ⟨S i, fgOf hf i⟩, ⟨?_, hr⟩, hτ⟩
    rw [show sz (fun i => ((⟨S i, fgOf hf i⟩ : ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG}) : Submodule (𝓞 I.E) (Fin I.n → I.E))) x = τ from hτ]
    exact hf
  have hTyp' : ∀ x S, P S x → HasType I x j (sz S x) := fun x S hP => ⟨S, hP.1, hP.2⟩
  have huniq : ∀ x τ τ', HasType I x j τ → HasType I x j τ' → τ = τ' := by
    rintro x τ τ' ⟨S, hf, -⟩ ⟨S', hf', -⟩
    have hSS := flag_unique I x hf hf'
    subst hSS
    obtain ⟨-, -, -, -, h1, -⟩ := hf
    obtain ⟨-, -, -, -, h1', -⟩ := hf'
    funext i
    rw [← (h1 i).2.2.2, ← (h1' i).2.2.2]
  let s : I.GA → Fin a → ℝ := fun x => if h : ∃ τ, HasType I x j τ then h.choose else 0
  have hs : ∀ x τ, HasType I x j τ → s x = τ := by
    intro x τ hx
    show (if h : ∃ τ, HasType I x j τ then h.choose else 0) = τ
    rw [dif_pos ⟨τ, hx⟩]
    exact huniq x _ _ (Exists.choose_spec _) hx
  have hD : {x : I.GA | ∃ τ, HasType I x j τ} =
      ⋃ S' : Fin (a + 1) → ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG}, {x | P (fun i => (S' i).1) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨τ, hx⟩
      obtain ⟨S', hP, -⟩ := hTyp x τ hx
      exact ⟨S', hP⟩
    · rintro ⟨S', hP⟩
      exact ⟨_, hTyp' x _ hP⟩
  refine ⟨s, ?_, ?_, hs⟩
  · intro B hB
    have e : s ⁻¹' B = (⋃ S' : Fin (a + 1) → ↥{N : Submodule (𝓞 I.E) (Fin I.n → I.E) | N.FG},
        ({x | P (fun i => (S' i).1) x} ∩ sz (fun i => (S' i).1) ⁻¹' B)) ∪
        ({x | ∃ τ, HasType I x j τ}ᶜ ∩ {_x | (0 : Fin a → ℝ) ∈ B}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      by_cases hx : ∃ τ, HasType I x j τ
      · obtain ⟨τ, hxτ⟩ := hx
        rw [hs x τ hxτ]
        constructor
        · intro hB'
          obtain ⟨S', hP, hsz⟩ := hTyp x τ hxτ
          exact Or.inl ⟨S', hP, by rw [hsz]; exact hB'⟩
        · rintro (⟨S', hP, hB'⟩ | ⟨hn, -⟩)
          · rwa [huniq x _ _ (hTyp' x _ hP) hxτ] at hB'
          · exact (hn ⟨τ, hxτ⟩).elim
      · have h0 : s x = 0 := by
          show (if h : ∃ τ, HasType I x j τ then h.choose else 0) = 0
          rw [dif_neg hx]
        rw [h0]
        constructor
        · intro hB'
          exact Or.inr ⟨hx, hB'⟩
        · rintro (⟨S', hP, -⟩ | ⟨-, hB'⟩)
          · exact (hx ⟨_, hTyp' x _ hP⟩).elim
          · exact hB'
    rw [e]
    refine (MeasurableSet.iUnion fun S' => (hPm _).2 B hB).union ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.const _)
    rw [hD]
    exact (MeasurableSet.iUnion fun S' => (hPm _).1).compl
  · rw [hD]
    exact MeasurableSet.iUnion fun S' => (hPm _).1
end GlobalTheory.FlagMeas
