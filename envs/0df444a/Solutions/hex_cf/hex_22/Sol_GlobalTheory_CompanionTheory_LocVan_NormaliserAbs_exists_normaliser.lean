-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.NormaliserAbs.exists_normaliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:43:08.004466+00:00
-- url     : https://prove2.me/submissions/7e73b314-364d-4973-85ba-1560c9f5b436

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_4f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.NormaliserAbs
namespace GlobalTheory.CompanionTheory.LocVan.NormaliserAbs
theorem _root_.solution {H X : Type} [MeasurableSpace H] [MeasurableSpace X] (ν : Measure H)
    [SFinite ν]
    (act : H → X → X) (hact : Measurable (fun p : H × X => act p.1 p.2))
    (r : H → H → H) (hr : ∀ h₀, MeasurePreserving (r h₀) ν ν)
    (hrr : ∀ h₀ h x, act (r h₀ h) x = act h (act h₀ x))
    (D Z : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i)) (hZ : ∀ i, MeasurableSet (Z i))
    (hinv : ∀ i h x, act h x ∈ Z i ↔ x ∈ Z i) (hcov : ∀ x, ∃ i, x ∈ Z i)
    (hfin : ∀ i x, ν {h | act h x ∈ D i} ≠ ⊤)
    (hpos : ∀ i x, x ∈ Z i → ν {h | act h x ∈ D i} ≠ 0)
    (S : Set (X → X)) (hSD : ∀ s ∈ S, ∀ i x, s x ∈ D i ↔ x ∈ D i)
    (hSZ : ∀ s ∈ S, ∀ i x, s x ∈ Z i ↔ x ∈ Z i)
    (hSa : ∀ s ∈ S, ∀ h, ∃ s' ∈ S, ∀ x, act h (s x) = s' (act h x)) :
    ∃ ρ : X → ℝ≥0∞, Measurable ρ ∧ (∀ x, ∫⁻ h, ρ (act h x) ∂ν = 1) ∧
      ∀ s ∈ S, ∀ x, ρ (s x) = ρ x := by
  classical
  set E : ℕ → Set X := fun i => D i \ ⋃ j : {j // j < i}, Z j with hE
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    (hD i).diff (MeasurableSet.iUnion fun j => hZ j)
  set b : X → ℝ≥0∞ := fun x => ∑' i, (E i).indicator (1 : X → ℝ≥0∞) x with hb
  have hbm : Measurable b :=
    Measurable.ennreal_tsum fun i => measurable_one.indicator (hEm i)
  set B : X → ℝ≥0∞ := fun x => ∫⁻ h, b (act h x) ∂ν with hB
  have hBm : Measurable B :=
    Measurable.lintegral_prod_left' (μ := ν) (f := fun p : H × X => b (act p.1 p.2)) (hbm.comp hact)
  have hsec : ∀ x, Measurable fun h => act h x := fun x =>
    hact.comp (measurable_id.prodMk measurable_const)
  have hind : ∀ (i : ℕ) (x : X),
      ∫⁻ h, (D i).indicator (1 : X → ℝ≥0∞) (act h x) ∂ν = ν {h | act h x ∈ D i} := by
    intro i x
    have hm : MeasurableSet {h | act h x ∈ D i} := hsec x (hD i)
    have : (fun h => (D i).indicator (1 : X → ℝ≥0∞) (act h x))
        = {h | act h x ∈ D i}.indicator 1 := by
      funext h
      by_cases hh : act h x ∈ D i
      · simp [Set.indicator, hh]
      · simp [Set.indicator, hh]
    rw [this, lintegral_indicator_one hm]

  have hBpos : ∀ x, B x ≠ 0 ∧ B x ≠ ⊤ := by
    intro x
    have hex := hcov x
    set i₀ := Nat.find hex with hi₀
    have hxi : x ∈ Z i₀ := Nat.find_spec hex
    have hmin : ∀ j < i₀, x ∉ Z j := fun j hj => Nat.find_min hex hj
    have hup : ∀ h, b (act h x) ≤
        ∑ i ∈ Finset.range (i₀ + 1), (D i).indicator (1 : X → ℝ≥0∞) (act h x) := by
      intro h
      have hz : ∀ i ∉ Finset.range (i₀ + 1), (E i).indicator (1 : X → ℝ≥0∞) (act h x) = 0 := by
        intro i hi
        have hlt : i₀ < i := by simpa [Nat.lt_succ_iff] using hi
        apply Set.indicator_of_notMem
        intro hmem
        apply hmem.2
        exact Set.mem_iUnion.2 ⟨⟨i₀, hlt⟩, (hinv i₀ h x).2 hxi⟩
      rw [hb]
      simp only
      rw [tsum_eq_sum hz]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Set.indicator_le_indicator_of_subset Set.diff_subset (fun _ => zero_le) _
    have hlow : ∀ h, (D i₀).indicator (1 : X → ℝ≥0∞) (act h x) ≤ b (act h x) := by
      intro h
      have : (D i₀).indicator (1 : X → ℝ≥0∞) (act h x)
          = (E i₀).indicator (1 : X → ℝ≥0∞) (act h x) := by
        by_cases hh : act h x ∈ D i₀
        · have hmem : act h x ∈ E i₀ := by
            refine ⟨hh, fun hu => ?_⟩
            obtain ⟨⟨j, hj⟩, hjz⟩ := Set.mem_iUnion.1 hu
            exact hmin j hj ((hinv j h x).1 hjz)
          simp [Set.indicator, hh, hmem]
        · have hmem : act h x ∉ E i₀ := fun hm => hh hm.1
          simp [Set.indicator, hh, hmem]
      rw [this]
      exact ENNReal.le_tsum i₀
    constructor
    · intro h0
      have : ν {h | act h x ∈ D i₀} ≤ B x := by
        rw [← hind]
        exact lintegral_mono hlow
      exact hpos i₀ x hxi (le_antisymm (h0 ▸ this) zero_le)
    · have h1 : B x ≤ ∑ i ∈ Finset.range (i₀ + 1), ν {h | act h x ∈ D i} := by
        calc B x ≤ ∫⁻ h, ∑ i ∈ Finset.range (i₀ + 1),
              (D i).indicator (1 : X → ℝ≥0∞) (act h x) ∂ν := lintegral_mono hup
          _ = ∑ i ∈ Finset.range (i₀ + 1),
              ∫⁻ h, (D i).indicator (1 : X → ℝ≥0∞) (act h x) ∂ν := by
              refine lintegral_finset_sum _ fun i _ => ?_
              exact (measurable_one.indicator (hD i)).comp (hsec x)
          _ = _ := Finset.sum_congr rfl fun i _ => hind i x
      exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => hfin i x) h1
  have hBact : ∀ h₀ x, B (act h₀ x) = B x := by
    intro h₀ x
    have hg : Measurable fun h => b (act h x) := hbm.comp (hsec x)
    calc B (act h₀ x) = ∫⁻ h, b (act (r h₀ h) x) ∂ν :=
          lintegral_congr fun h => by rw [hrr]
      _ = B x := (hr h₀).lintegral_comp hg
  have hbS : ∀ s ∈ S, ∀ x, b (s x) = b x := by
    intro s hs x
    refine tsum_congr fun i => ?_
    have hiff : s x ∈ E i ↔ x ∈ E i := by
      simp only [hE, Set.mem_diff, Set.mem_iUnion, hSD s hs, hSZ s hs]
    by_cases hx : x ∈ E i
    · simp [Set.indicator, hx, hiff.2 hx]
    · have : s x ∉ E i := fun h => hx (hiff.1 h)
      simp [Set.indicator, hx, this]
  have hBS : ∀ s ∈ S, ∀ x, B (s x) = B x := by
    intro s hs x
    refine lintegral_congr fun h => ?_
    obtain ⟨s', hs', he⟩ := hSa s hs h
    rw [he, hbS s' hs']
  refine ⟨fun x => b x / B x, hbm.div hBm, ?_, ?_⟩
  · intro x
    have : (fun h => b (act h x) / B (act h x)) = fun h => b (act h x) * (B x)⁻¹ := by
      funext h
      rw [hBact, div_eq_mul_inv]
    simp only [this]
    have hgm : Measurable fun h => b (act h x) := hbm.comp (hsec x)
    rw [lintegral_mul_const _ hgm]
    exact ENNReal.mul_inv_cancel (hBpos x).1 (hBpos x).2
  · intro s hs x
    simp only [hbS s hs, hBS s hs]
end GlobalTheory.CompanionTheory.LocVan.NormaliserAbs
