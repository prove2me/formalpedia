-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.EulerInt.euler_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:46.851294+00:00
-- url     : https://prove2.me/submissions/1bfa8512-6b89-48d0-929a-08eec89d8a79

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_f1.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductLocallyFinite
import Theorems.hex_91.hex_e5.Thm_GlobalTheory_CompanionTheory_SW_EulerInt_integral_box
import Theorems.hex_fe.hex_16.Thm_GlobalTheory_CompanionTheory_SW_EulerInt_infinite_adeles_t2Space
import Theorems.hex_19.hex_76.Thm_GlobalTheory_CompanionTheory_SW_EulerInt_sc_ainf
import Theorems.hex_25.hex_b9.Thm_GlobalTheory_CompanionTheory_SW_EulerInt_finprod_eq_indicator
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_AbsTprod_abs_tprod
import Theorems.hex_58.hex_56.Thm_GlobalTheory_CompanionTheory_SW_AbsTprod_tprod_nonneg_of_nonneg
import Theorems.hex_06.hex_20.Thm_GlobalTheory_T_adeles_locally_compact_second_countable
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_T_adelic_tuple_projections
import Theorems.hex_64.hex_f0.Thm_GlobalTheory_T_completion_is_local_ring
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.EulerInt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (n M : ℕ) (I : Measure (Fin n → Fin M → AF F ⊗[F] E)) (minf : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (m : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E)), IsEulerProd b I 1 minf m → IsLocallyFiniteMeasure minf → (∀ v, IsLocallyFiniteMeasure (m v)) → ∀ (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) (Φinf : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ) (Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ) (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ), Continuous Φinf → HasCompactSupport Φinf → IsPureFin b Φf Φv → IsProdInfFin Φ Φinf Φf → Measurable Φ ∧ Integrable Φ I ∧ Multipliable (fun v => ∫ X, Φv v X ∂(m v)) ∧ ∫ X, Φ X ∂I = (∫ X, Φinf X ∂minf) * ∏' v, ∫ X, Φv v X ∂(m v) := by
  intro F E _ _ _ _ _ σ hCM d b n M I minf m hEu hminf hm Φ Φinf Φf Φv hc hcs hpure hprod
  classical
  obtain ⟨hpi, hpf, hpv, hlat, hint, hae, -, -, -⟩ := GlobalTheory.T.adelic_tuple_projections F E σ hCM d b n M
  obtain ⟨⟨lcA, scA, t2A⟩, -⟩ := GlobalTheory.T.adeles_locally_compact_second_countable F
  haveI := lcA
  haveI := scA
  haveI := t2A
  haveI : T2Space (Ainf F) := GlobalTheory.CompanionTheory.SW.EulerInt.infinite_adeles_t2Space F
  haveI : SecondCountableTopology (Ainf F) := GlobalTheory.CompanionTheory.SW.EulerInt.sc_ainf F scA
  have KA := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (AF F)
  have KI := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (Ainf F)
  haveI : SecondCountableTopology (Ainf F ⊗[F] E) := KI.2.2.1
  haveI : BorelSpace (Fin n → Fin M → AF F ⊗[F] E) := KA.2.2.2.2.2.2.2.1 n M
  haveI : BorelSpace (Fin n → Fin M → Ainf F ⊗[F] E) := KI.2.2.2.2.2.2.2.1 n M
  have KVb : ∀ v : HeightOneSpectrum (𝓞 F), SecondCountableTopology (Fv F v ⊗[F] E) ∧
      BorelSpace (Fin n → Fin M → Fv F v ⊗[F] E) := by
    intro v
    obtain ⟨h1, h2, h3, h4, -⟩ := GlobalTheory.T.completion_is_local_ring F v
    haveI := h1
    haveI := h2
    haveI := h3
    haveI := h4
    have K := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (Fv F v)
    exact ⟨K.2.2.1, K.2.2.2.2.2.2.2.1 n M⟩
  haveI : ∀ v : HeightOneSpectrum (𝓞 F), SecondCountableTopology (Fv F v ⊗[F] E) := fun v => (KVb v).1
  haveI : ∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (Fin n → Fin M → Fv F v ⊗[F] E) := fun v => (KVb v).2
  haveI : SigmaFinite minf := inferInstance
  haveI : ∀ v, SigmaFinite (m v) := fun v => inferInstance
  obtain ⟨-, hsum, S₀, hEP⟩ := hEu
  have hbad := hpure.2.1
  let S : Finset (HeightOneSpectrum (𝓞 F)) := S₀ ∪ (Filter.eventually_cofinite.1 hbad).toFinset
  have hS : ∀ v, v ∉ S → Φv v = (latV b v).indicator 1 := by
    intro v hv
    by_contra h
    exact hv (Finset.mem_union_right _ (by simpa using h))
  have hSS : S₀ ⊆ S := Finset.subset_union_left
  let Ψ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ :=
    fun Y => Φinf (projInf Y) * ∏ v ∈ S, Φv v (projV v (projFin Y))
  have hΦ : Φ = (intOff b S).indicator Ψ := by
    funext X
    rw [hprod X, hpure.2.2 (projFin X), GlobalTheory.CompanionTheory.SW.EulerInt.finprod_eq_indicator b Φv S hS hae X]
    by_cases hX : X ∈ intOff b S
    · simp [Set.indicator_of_mem hX, Ψ]
    · simp [Set.indicator_of_notMem hX]
  have hcv : ∀ v, Continuous (Φv v) := fun v => (hpure.1 v).1.continuous
  have hΨc : Continuous Ψ :=
    (hc.comp hpi).mul (continuous_finset_prod _ fun v _ => (hcv v).comp ((hpv v).comp hpf))
  have hmI : MeasurableSet (intOff b S : Set (Fin n → Fin M → AF F ⊗[F] E)) := (hint S).measurableSet
  let a : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (m v (latV b v)).toReal
  have hmul : Multipliable (fun v : {v // v ∉ S} => a v.1) :=
    ((GlobalTheory.CompanionTheory.SW.AbsTprod.abs_tprod _ a hsum).2.1 S).1
  have hT0 : 0 ≤ ∏' v : {v // v ∉ S}, a v.1 :=
    GlobalTheory.CompanionTheory.SW.AbsTprod.tprod_nonneg_of_nonneg hmul fun _ => ENNReal.toReal_nonneg
  let c : ℝ≥0 := ⟨∏' v : {v // v ∉ S}, a v.1, hT0⟩
  let P : (Fin n → Fin M → AF F ⊗[F] E) → (Fin n → Fin M → Ainf F ⊗[F] E) ×
      ∀ i : S, (Fin n → Fin M → Fv F i.1 ⊗[F] E) :=
    fun X => (projInf X, fun i => projV i.1 (projFin X))
  have hP : Measurable P :=
    hpi.measurable.prodMk (measurable_pi_lambda _ fun i => ((hpv i.1).comp hpf).measurable)
  have hbox : ∀ (A : Set (Fin n → Fin M → Ainf F ⊗[F] E))
      (B : ∀ i : S, Set (Fin n → Fin M → Fv F i.1 ⊗[F] E)), MeasurableSet A →
      (∀ i, MeasurableSet (B i)) →
      (I.restrict (intOff b S)) (P ⁻¹' (A ×ˢ Set.univ.pi B)) =
        (c : ℝ≥0∞) * (minf A * ∏ i : S, m i.1 (B i)) := by
    intro A B hA hB
    let φinf : (Fin n → Fin M → Ainf F ⊗[F] E) → ℝ≥0∞ := A.indicator 1
    let φ : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℝ≥0∞ :=
      fun v => if h : v ∈ S then (B ⟨v, h⟩).indicator 1 else 0
    have hφS : ∀ i : S, φ i.1 = (B i).indicator 1 := fun i => by simp [φ]
    have hφm : ∀ v, Measurable (φ v) := by
      intro v
      by_cases h : v ∈ S
      · rw [hφS ⟨v, h⟩]
        exact measurable_one.indicator (hB _)
      · simp only [φ, dif_neg h]
        exact measurable_const
    have e := hEP S hSS φinf φ (measurable_one.indicator hA) hφm
    have hPm : MeasurableSet (P ⁻¹' (A ×ˢ Set.univ.pi B)) :=
      hP (hA.prod (MeasurableSet.univ_pi hB))
    have hl : pureL b S φinf φ = (P ⁻¹' (A ×ˢ Set.univ.pi B) ∩ intOff b S).indicator 1 := by
      funext X
      have hpr : ∏ v ∈ S, φ v (projV v (projFin X)) =
          ∏ i : S, (B i).indicator (1 : (Fin n → Fin M → Fv F i.1 ⊗[F] E) → ℝ≥0∞) (projV i.1 (projFin X)) := by
        rw [← Finset.prod_coe_sort S (fun v => φ v (projV v (projFin X)))]
        exact Finset.prod_congr rfl fun i _ => by rw [hφS i]
      unfold pureL
      by_cases hX : X ∈ intOff b S
      · rw [Set.indicator_of_mem hX, hpr]
        by_cases hPX : P X ∈ A ×ˢ Set.univ.pi B
        · rw [Set.indicator_of_mem (show X ∈ _ ∩ _ from ⟨hPX, hX⟩)]
          have h1 : projInf X ∈ A := hPX.1
          have h2 : ∀ i : S, projV i.1 (projFin X) ∈ B i := fun i => hPX.2 i (Set.mem_univ i)
          simp [φinf, h1, h2]
        · rw [Set.indicator_of_notMem (fun h => hPX h.1)]
          by_cases h1 : projInf X ∈ A
          · have h2 : ¬ ∀ i : S, projV i.1 (projFin X) ∈ B i := fun h2 =>
              hPX ⟨h1, fun i _ => h2 i⟩
            push Not at h2
            obtain ⟨i, hi⟩ := h2
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), mul_zero]
          · simp [φinf, h1]
      · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h => hX h.2)]
    have e1 : ∫⁻ X, φinf X ∂minf = minf A := lintegral_indicator_one hA
    have e2 : ∏ v ∈ S, ∫⁻ X, φ v X ∂(m v) = ∏ i : S, m i.1 (B i) := by
      rw [← Finset.prod_coe_sort S (fun v => ∫⁻ X, φ v X ∂(m v))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hφS i]
      exact lintegral_indicator_one (hB i)
    rw [hl, lintegral_indicator_one (hPm.inter hmI), e1, e2,
      ENNReal.ofReal_eq_coe_nnreal hT0] at e
    rw [Measure.restrict_apply hPm, e]
    simp only [ENNReal.coe_one, one_mul]
    exact mul_comm _ _
  have hinf : Integrable Φinf minf := hc.integrable_of_hasCompactSupport hcs
  have hvi : ∀ v, Integrable (Φv v) (m v) := fun v =>
    (hcv v).integrable_of_hasCompactSupport (hpure.1 v).2
  obtain ⟨hI, hInt⟩ := GlobalTheory.CompanionTheory.SW.EulerInt.integral_box
    (Z := fun i : S => Fin n → Fin M → Fv F i.1 ⊗[F] E)
    (I.restrict (intOff b S)) minf (fun i : S => m i.1) c P hP hbox Φinf (fun i => Φv i.1) hinf
    (fun i => hvi i.1)
  have hΨeq : (fun X => Φinf (P X).1 * ∏ i : S, Φv i.1 ((P X).2 i)) = Ψ := by
    funext X
    exact congrArg (Φinf (projInf X) * ·)
      (Finset.prod_coe_sort S (fun v => Φv v (projV v (projFin X))))
  rw [hΨeq] at hInt hI
  have hvS : ∀ v, v ∉ S → ∫ X, Φv v X ∂(m v) = ((a v : ℝ) : ℂ) := by
    intro v hv
    have hl : MeasurableSet (latV b v : Set (Fin n → Fin M → Fv F v ⊗[F] E)) :=
      (hlat v).2.measurableSet
    rw [hS v hv]
    have := integral_indicator_const (μ := m v) (1 : ℂ) hl
    change ∫ X, (latV b v).indicator (fun _ => (1 : ℂ)) X ∂(m v) = _
    simpa [Measure.real, a] using this
  have hHP : HasProd (fun v => ∫ X, Φv v X ∂(m v))
      ((∏ v ∈ S, ∫ X, Φv v X ∂(m v)) * ((∏' v : {v // v ∉ S}, a v.1 : ℝ) : ℂ)) := by
    refine HasProd.mul_isCompl (s := (S : Set (HeightOneSpectrum (𝓞 F)))) (t := (S : Set _)ᶜ)
      isCompl_compl (S.hasProd _) ?_
    have h := hmul.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    have hfun : ((fun v => ∫ X, Φv v X ∂(m v)) ∘ Subtype.val :
          ↥((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ) → ℂ) =
        (Complex.ofRealHom ∘ fun v : {v // v ∉ S} => a v.1) := by
      funext v
      exact hvS v.1 v.2
    rw [hfun]
    exact h
  refine ⟨?_, ?_, hHP.multipliable, ?_⟩
  · rw [hΦ]
    exact hΨc.measurable.indicator hmI
  · rw [hΦ]
    exact (integrable_indicator_iff hmI).2 hI
  · rw [hHP.tprod_eq, hΦ, integral_indicator hmI, hInt,
      Finset.prod_coe_sort S (fun v => ∫ X, Φv v X ∂(m v))]
    have hcc : ((c : ℝ) : ℂ) = ((∏' v : {v // v ∉ S}, a v.1 : ℝ) : ℂ) := rfl
    rw [hcc]
    ring
end GlobalTheory.CompanionTheory.SW.EulerInt
