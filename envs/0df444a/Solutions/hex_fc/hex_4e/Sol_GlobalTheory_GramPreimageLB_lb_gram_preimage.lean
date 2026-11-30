-- Prove2me | solution 1 for GlobalTheory.GramPreimageLB.lb_gram_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:22.179822+00:00
-- url     : https://prove2.me/submissions/a5a65030-2307-4f22-9e1d-993b9848dc11

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_ed.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExistsUnifFv
import Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
import Definitions.hex_b4.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSec
import Definitions.hex_1d.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHF
import Definitions.hex_71.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_MeasureEqOfCos
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapPreimageVolumeLowerBound
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_GramPreimageLB_diffOpenOnLattice_of
import Theorems.hex_42.hex_fb.Thm_GlobalTheory_GramPreimageLB_gramFiltration_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_12.Thm_GlobalTheory_LocalUnitaryTop_top_facts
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
import Theorems.hex_73.hex_db.Thm_PI_VolStabS_HasDens_add
import Theorems.hex_e3.hex_a3.Thm_PI_VolStabS_HasDens_sub
import Theorems.hex_c7.hex_c7.Thm_PI_VolStabS_continuous_gramH
import Theorems.hex_33.hex_41.Thm_PI_VolStabS_cosDens_holds
import Theorems.hex_37.hex_b3.Thm_PI_VolStabS_cos_ratio
import Theorems.hex_9d.hex_8e.Thm_PI_VolStabS_isCOBasis_latSub
import Theorems.hex_33.hex_d2.Thm_PI_VolStabS_isCompact_cos
import Theorems.hex_bb.hex_2e.Thm_PI_VolStabS_locallyCompact_Fv
import Theorems.hex_88.hex_2b.Thm_PI_VolStabS_secGram_holds
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open GlobalTheory GlobalTheory.GramPreimageLB
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolStabS Topology Filter
open scoped TensorProduct ENNReal
namespace GlobalTheory.GramPreimageLB
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E),
    IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (a : ℕ)
    (μ : Measure (Fin a → Fin n → Fv F v ⊗[F] E)) (ν : Measure (HermR (Fv F v) σ a)),
    μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → ∀ (x : Fin a → Fin n → Fv F v ⊗[F] E)
    (S0 : HermR (Fv F v) σ a), LinearIndependent (Fv F v ⊗[F] E) x →
    gramR (Fv F v) σ J x = (S0 : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) →
    ∀ W : Set (Fin a → Fin n → Fv F v ⊗[F] E), IsOpen W → x ∈ W →
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∃ N ∈ nhds S0, ∀ S ⊆ N, MeasurableSet S →
      c * ν S ≤ μ ((gramR (Fv F v) σ J) ⁻¹' (Subtype.val '' S) ∩ W) := by
  intro F E _ _ _ _ _ σ hCM n J hJ v a μ ν hμ hν x S0 hx hxS0 W hW hxW
  obtain ⟨t1, t2, t3, t4, -⟩ := GlobalTheory.LocalUnitaryTop.top_facts F E σ hCM n J hJ v
  haveI := t1
  haveI := t2
  haveI := t3
  haveI := t4
  haveI := locallyCompact_Fv F v
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI : BorelSpace (HermR (Fv F v) σ a) := ⟨rfl⟩
  haveI : T2Space (Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) :=
    inferInstanceAs (T2Space (Fin a → Fin a → Fv F v ⊗[F] E))
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  have hσ : ∀ y, σ (σ y) = y := sigma_invol σ hCM.2.2.2
  have hpre : ∀ S : Set (HermR (Fv F v) σ a), (gramR (Fv F v) σ J) ⁻¹' (Subtype.val '' S) =
      (gramH (Fv F v) σ hσ J hJ.1) ⁻¹' S := by
    intro S
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨s, hs, hsy⟩
      have : gramH (Fv F v) σ hσ J hJ.1 y = s := Subtype.ext hsy.symm
      rw [this]
      exact hs
    · intro hy
      exact ⟨_, hy, rfl⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · haveI : Subsingleton (HermR (Fv F v) σ 0) :=
      ⟨fun s t => Subtype.ext (Matrix.ext fun i => i.elim0)⟩
    have hWu : W = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hxW
    have hμpos : μ Set.univ ≠ 0 := (isOpen_univ.measure_pos μ ⟨x, trivial⟩).ne'
    have hμfin : μ Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
    have hνpos : ν Set.univ ≠ 0 := (isOpen_univ.measure_pos ν ⟨S0, trivial⟩).ne'
    have hνfin : ν Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
    refine ⟨μ Set.univ / ν Set.univ, ENNReal.div_pos hμpos hνfin, ENNReal.div_ne_top hμfin hνpos,
      Set.univ, Filter.univ_mem, ?_⟩
    intro S _ _
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp
    · have hS : S = Set.univ := Set.eq_univ_of_forall fun t => Subsingleton.elim s t ▸ hs
      rw [hS, hpre, Set.preimage_univ, hWu, Set.univ_inter, ENNReal.div_mul_cancel hνpos hνfin]
  · let b := Module.finBasis F E
    set G := gramH (n := a) (Fv F v) σ hσ J hJ.1 with hGdef
    have hGx : G x = S0 := Subtype.ext hxS0
    obtain ⟨N, hN, hd⟩ :=
      gramFiltration_of (diffOpenOnLattice_of secGram_holds) F E σ hσ n J hJ.1 hJ.2 a ha1 v _ b x hx
    have hWx : (fun w => x + w) ⁻¹' W ∈ 𝓝 (0 : Fin a → Fin n → Fv F v ⊗[F] E) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hW.mem_nhds hxW)
    obtain ⟨Λ0, hB, -, -, hsub⟩ := isCOBasis_latSub b v a n _ (inter_mem hN hWx)
    obtain ⟨Λ, H, D, h0, hΛo, hΛc, hΛa, hHo, hHc, hHb, hD, hyp⟩ :=
      hd x (by rw [sub_self]; exact mem_of_mem_nhds hN) Λ0 hB (fun z hz => (hsub hz).1)
    have hΛW : ∀ z, z - x ∈ Λ 0 → z ∈ W := by
      intro z hz
      rw [h0] at hz
      have h := (hsub hz).2
      simp only [Set.mem_preimage, add_sub_cancel] at h
      exact h
    have hHa : Antitone H := by
      intro i j hij
      rw [← hD, ← hD]
      exact AddSubgroup.map_mono (hΛa hij)
    have hDW : ∀ k Z, Z ∈ Λ k → D Z ∈ H k := fun k Z hZ => hD k ▸ AddSubgroup.mem_map_of_mem D hZ
    set Q : Set (Fin a → Fin n → Fv F v ⊗[F] E) := {z | z - x ∈ Λ 0} with hQ
    set C : Set (HermR (Fv F v) σ a) := {z | z - S0 ∈ H 0} with hC
    have hQc : IsCompact Q := isCompact_cos (Λ 0) (hΛc 0) x
    have hCc : IsCompact C := isCompact_cos (H 0) (hHc 0) S0
    have hCo : IsOpen C := (hHo 0).preimage (continuous_id.sub continuous_const)
    have hQC : ∀ z ∈ Q, G z ∈ C := by
      intro z hz
      have h1 := hyp 0 0 (Λ 0).zero_mem (z - x) hz
      have e1 : x + 0 + (z - x) = z := by abel
      rw [e1, add_zero] at h1
      show G z - S0 ∈ H 0
      have e : G z - S0 = (G z - G x - D (z - x)) + D (z - x) := by rw [hGx]; abel
      rw [e]
      exact (H 0).add_mem (hHa (Nat.zero_le 1) h1) (hDW 0 _ hz)
    have hGm : Measurable G := (continuous_gramH (Fv F v) σ hσ J hJ.1).measurable
    haveI : LocallyCompactSpace (HermR (Fv F v) σ a) :=
      (hHc 0).locallyCompactSpace_of_mem_nhds_of_addGroup ((hHo 0).mem_nhds (H 0).zero_mem)
    have hΛ0pos : μ (Λ 0 : Set (Fin a → Fin n → Fv F v ⊗[F] E)) ≠ 0 :=
      ((hΛo 0).measure_pos μ ⟨0, zero_mem _⟩).ne'
    have hΛ0fin : μ (Λ 0 : Set (Fin a → Fin n → Fv F v ⊗[F] E)) ≠ ⊤ :=
      ((hΛc 0).measure_lt_top).ne
    have hH0pos : ν (H 0 : Set (HermR (Fv F v) σ a)) ≠ 0 :=
      ((hHo 0).measure_pos ν ⟨0, zero_mem _⟩).ne'
    have hH0fin : ν (H 0 : Set (HermR (Fv F v) σ a)) ≠ ⊤ := ((hHc 0).measure_lt_top).ne
    set κ := μ (Λ 0 : Set (Fin a → Fin n → Fv F v ⊗[F] E)) / ν (H 0 : Set (HermR (Fv F v) σ a))
      with hκ
    let m : Measure (HermR (Fv F v) σ a) := (μ.restrict Q).map G
    have hm : ∀ s, MeasurableSet s → m s = μ (G ⁻¹' s ∩ Q) := fun s hs => by
      rw [Measure.map_apply hGm hs, Measure.restrict_apply (hGm hs)]
    haveI : IsFiniteMeasure m := by
      refine ⟨?_⟩
      rw [hm _ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]
      exact hQc.measure_lt_top
    have hmC : m Cᶜ = 0 := by
      rw [hm _ hCo.measurableSet.compl]
      have : G ⁻¹' Cᶜ ∩ Q = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun z hz => hz.1 (hQC z hz.2)
      rw [this, measure_empty]
    have hcos : ∀ k h, h - S0 ∈ H 0 → m {z | z - h ∈ H k} = κ * ν {z | z - h ∈ H k} := by
      intro k h hh
      have hmeas : MeasurableSet {z : HermR (Fv F v) σ a | z - h ∈ H k} :=
        ((hHo k).preimage (continuous_id.sub continuous_const)).measurableSet
      have hνt : ν {z | z - h ∈ H k} = ν (H k) := by
        have : {z : HermR (Fv F v) σ a | z - h ∈ H k} = (fun w => w + -h) ⁻¹' (H k : Set _) := by
          ext z
          simp [sub_eq_add_neg]
        rw [this, measure_preimage_add_right]
      have hyT : G x - h ∈ H 0 := by
        rw [hGx]
        have := (H 0).neg_mem hh
        rwa [neg_sub] at this
      have e := cos_ratio μ ν Λ H hΛo hΛa hHo hHc D hD G x hyp h hyT k
      rw [hm _ hmeas, hνt, Set.inter_comm]
      calc μ (Q ∩ G ⁻¹' {z | z - h ∈ H k})
          = μ (Q ∩ G ⁻¹' {z | z - h ∈ H k}) * ν (H 0 : Set (HermR (Fv F v) σ a)) /
              ν (H 0 : Set (HermR (Fv F v) σ a)) :=
            (ENNReal.mul_div_cancel_right hH0pos hH0fin).symm
        _ = μ (Λ 0 : Set (Fin a → Fin n → Fv F v ⊗[F] E)) * ν (H k : Set (HermR (Fv F v) σ a)) /
              ν (H 0 : Set (HermR (Fv F v) σ a)) := by rw [e]
        _ = κ * ν (H k : Set (HermR (Fv F v) σ a)) := ENNReal.mul_div_right_comm
    have hcmp := cosDens_holds (HermR (Fv F v) σ a) ν m inferInstance H hHo hHc hHa hHb S0 κ hmC hcos
    have hκpos : 0 < κ := ENNReal.div_pos_iff.2 ⟨hΛ0pos, hH0fin⟩
    have hκfin : κ ≠ ⊤ := ENNReal.div_ne_top hΛ0fin hH0pos
    refine ⟨κ, hκpos, hκfin, C, hCo.mem_nhds (by simp [hC, (H 0).zero_mem]), ?_⟩
    intro S hSC hSm
    rw [hpre]
    have hνS : ν S ≠ ⊤ := ne_top_of_le_ne_top hCc.measure_lt_top.ne (measure_mono hSC)
    haveI : SecondCountableTopology (Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) :=
      inferInstanceAs (SecondCountableTopology (Fin a → Fin a → Fv F v ⊗[F] E))
    haveI : SecondCountableTopology (HermR (Fv F v) σ a) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    haveI : ν.Regular := Measure.regular_of_isAddLeftInvariant (hHc 0)
      ⟨0, mem_interior_iff_mem_nhds.2 ((hHo 0).mem_nhds (H 0).zero_mem)⟩ hH0fin
    rw [hSm.measure_eq_iSup_isCompact_of_ne_top hνS, ENNReal.mul_iSup]
    refine iSup_le fun K => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hKS => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hKc => ?_
    have e := hcmp K hKc
    rw [Set.inter_eq_left.2 (hKS.trans hSC)] at e
    rw [← e]
    calc m K ≤ m S := measure_mono hKS
      _ = μ (G ⁻¹' S ∩ Q) := hm S hSm
      _ ≤ μ (G ⁻¹' S ∩ W) := measure_mono (Set.inter_subset_inter_right _ fun z hz => hΛW z hz)
end GlobalTheory.GramPreimageLB
