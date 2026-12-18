-- Prove2me | solution 2 for UnanimousConsent.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:08:49.1532+00:00
-- url     : https://prove2.me/submissions/398a0754-5f66-4d27-a1cd-0fe7a739c44e

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes

open MeasureTheory Set ProbabilityTheory UnanimousConsent Topology BoundedContinuousFunction
open scoped NNReal

private lemma integrable_bounded_of_prob {ψ : Posterior} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C) :
    Integrable f (ψ : Measure ℝ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine Integrable.of_bound hf_meas.aestronglyMeasurable C ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs]
  exact hC θ

private lemma measurable_integral_bounded {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C) :
    Measurable (fun ψ : Posterior => ∫ θ, f θ ∂(ψ : Measure ℝ)) := by
  have h1 : (fun ψ : Posterior => ∫ θ, f θ ∂(ψ : Measure ℝ)) =
      fun ψ : Posterior =>
        (∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ)).toReal -
          (∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ)).toReal := by
    ext ψ
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_bounded_of_prob hf_meas hf_bdd)
  rw [h1]
  have hm1 : Measurable (fun ψ : Posterior => ∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral hf_meas.ennreal_ofReal).comp measurable_subtype_coe
  have hm2 : Measurable (fun ψ : Posterior => ∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral hf_meas.neg.ennreal_ofReal).comp measurable_subtype_coe
  exact hm1.ennreal_toReal.sub hm2.ennreal_toReal

private lemma integral_bind_bounded {τ : Measure Posterior} [IsFiniteMeasure τ]
    {S : Set Posterior} (_hS_meas : MeasurableSet S) (hS_pos : τ S ≠ 0)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C) :
    let ν : Measure ℝ := (τ[|S]).bind (fun ψ : Posterior => (ψ : Measure ℝ))
    ∫ θ, f θ ∂ν = (τ.real S)⁻¹ * ∫ ψ in S, (∫ θ, f θ ∂(ψ : Measure ℝ)) ∂τ := by
  intro ν
  have hτ_top : τ S ≠ ⊤ := measure_ne_top τ S
  have : IsProbabilityMeasure (τ[|S]) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos hτ_top
  have h_coe : Measurable (fun ψ : Posterior => (ψ : Measure ℝ)) := measurable_subtype_coe
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ h_coe.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul, measure_univ]
  have hf_int_ν : Integrable f ν := by
    obtain ⟨C, hC⟩ := hf_bdd
    refine Integrable.of_bound hf_meas.aestronglyMeasurable C ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs]; exact hC θ
  have h_pos_lint : ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν =
      ∫⁻ ψ, ∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ) ∂(τ[|S]) :=
    Measure.lintegral_bind h_coe.aemeasurable hf_meas.ennreal_ofReal.aemeasurable
  have h_neg_lint : ∫⁻ θ, ENNReal.ofReal (-f θ) ∂ν =
      ∫⁻ ψ, ∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ) ∂(τ[|S]) :=
    Measure.lintegral_bind h_coe.aemeasurable hf_meas.neg.ennreal_ofReal.aemeasurable
  have h_pos_eq : (∫⁻ θ, ENNReal.ofReal (f θ) ∂ν).toReal =
      ∫ ψ, (∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ)).toReal ∂(τ[|S]) := by
    rw [h_pos_lint]
    refine (integral_toReal ?_ ?_).symm
    · exact (Measure.measurable_lintegral hf_meas.ennreal_ofReal).comp h_coe |>.aemeasurable
    · obtain ⟨C, hC⟩ := hf_bdd
      filter_upwards with ψ
      calc ∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ)
          ≤ ∫⁻ _θ, ENNReal.ofReal C ∂(ψ : Measure ℝ) := by
            refine lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_
            exact (le_abs_self _).trans (hC θ)
        _ = ENNReal.ofReal C := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
  have h_neg_eq : (∫⁻ θ, ENNReal.ofReal (-f θ) ∂ν).toReal =
      ∫ ψ, (∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ)).toReal ∂(τ[|S]) := by
    rw [h_neg_lint]
    refine (integral_toReal ?_ ?_).symm
    · exact (Measure.measurable_lintegral hf_meas.neg.ennreal_ofReal).comp h_coe |>.aemeasurable
    · obtain ⟨C, hC⟩ := hf_bdd
      filter_upwards with ψ
      calc ∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ)
          ≤ ∫⁻ _θ, ENNReal.ofReal C ∂(ψ : Measure ℝ) := by
            refine lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_
            exact (neg_le_abs _).trans (hC θ)
        _ = ENNReal.ofReal C := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
  have h_int1 : Integrable (fun ψ : Posterior => (∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ)).toReal) (τ[|S]) := by
    obtain ⟨C, hC⟩ := hf_bdd
    have hC_nn : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
    refine Integrable.of_bound ((Measure.measurable_lintegral hf_meas.ennreal_ofReal).comp h_coe).ennreal_toReal.aestronglyMeasurable C ?_
    filter_upwards with ψ
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.toReal_le_of_le_ofReal hC_nn ?_
    calc ∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ)
        ≤ ∫⁻ _θ, ENNReal.ofReal C ∂(ψ : Measure ℝ) :=
          lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC θ))
      _ = ENNReal.ofReal C := by simp
  have h_int2 : Integrable (fun ψ : Posterior => (∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ)).toReal) (τ[|S]) := by
    obtain ⟨C, hC⟩ := hf_bdd
    have hC_nn : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
    refine Integrable.of_bound ((Measure.measurable_lintegral hf_meas.neg.ennreal_ofReal).comp h_coe).ennreal_toReal.aestronglyMeasurable C ?_
    filter_upwards with ψ
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.toReal_le_of_le_ofReal hC_nn ?_
    calc ∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ)
        ≤ ∫⁻ _θ, ENNReal.ofReal C ∂(ψ : Measure ℝ) :=
          lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hC θ))
      _ = ENNReal.ofReal C := by simp
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int_ν, h_pos_eq, h_neg_eq,
    ← integral_sub h_int1 h_int2]
  have h_fn_eq : (fun ψ : Posterior =>
      (∫⁻ θ, ENNReal.ofReal (f θ) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ θ, ENNReal.ofReal (-f θ) ∂(ψ : Measure ℝ)).toReal) =
      fun ψ : Posterior => ∫ θ, f θ ∂(ψ : Measure ℝ) := by
    ext ψ
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_bounded_of_prob hf_meas hf_bdd)).symm
  rw [h_fn_eq]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def]

private noncomputable def avgPost (τ : Measure Posterior) (S : Set Posterior)
    (hS : τ S ≠ 0) (hτ : IsFiniteMeasure τ) : Posterior :=
  ⟨(τ[|S]).bind (fun ψ : Posterior => (ψ : Measure ℝ)), by
    have hτ_top : τ S ≠ ⊤ := measure_ne_top τ S
    have : IsProbabilityMeasure (τ[|S]) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS hτ_top
    have h_coe : Measurable (fun ψ : Posterior => (ψ : Measure ℝ)) := measurable_subtype_coe
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ h_coe.aemeasurable]
    simp⟩

private lemma basis_prob (U : Set (ProbabilityMeasure ℝ)) (hU : IsOpen U) {ψ : ProbabilityMeasure ℝ}
    (hψ : ψ ∈ U) :
    ∃ (I : Finset (ℝ →ᵇ ℝ≥0)) (V : (ℝ →ᵇ ℝ≥0) → Set ℝ≥0),
      (∀ f ∈ I, IsOpen (V f)) ∧
      ψ ∈ (⋂ f ∈ I, (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) ⁻¹' V f) ∧
      (⋂ f ∈ I, (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) ⁻¹' V f) ⊆ U := by
  have h1 : IsInducing (fun (μ : ProbabilityMeasure ℝ) (f : ℝ →ᵇ ℝ≥0) => μ.toWeakDualBCNN f) := by
    have ha : IsInducing (ProbabilityMeasure.toFiniteMeasure (Ω := ℝ)) :=
      (ProbabilityMeasure.toFiniteMeasure_isEmbedding ℝ).isInducing
    have hb : IsInducing (FiniteMeasure.toWeakDualBCNN (Ω := ℝ)) :=
      (FiniteMeasure.isEmbedding_toWeakDualBCNN ℝ).isInducing
    have hc : IsInducing (fun (x : WeakDual ℝ≥0 (ℝ →ᵇ ℝ≥0)) (f : ℝ →ᵇ ℝ≥0) => x f) := ⟨rfl⟩
    exact hc.comp (hb.comp ha)
  have hU_nhds : U ∈ nhds ψ := hU.mem_nhds hψ
  rw [h1.nhds_eq_comap, Filter.mem_comap] at hU_nhds
  rcases hU_nhds with ⟨W, hW_nhds, hW_sub⟩
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  rcases hW_nhds with ⟨I, V, hV_nhds, hV_sub⟩
  choose V' hV'_sub hV'_open hV'_mem using fun f => mem_nhds_iff.mp (hV_nhds f)
  refine ⟨I, V', fun f _ => hV'_open f, ?_, ?_⟩
  · simp only [mem_iInter, mem_preimage]
    intro f _
    exact hV'_mem f
  · intro μ hμ
    apply hW_sub
    apply hV_sub
    intro f hf
    simp only [mem_iInter, mem_preimage] at hμ
    exact hV'_sub f (hμ f hf)

private lemma eval_measurable (f : ℝ →ᵇ ℝ≥0) :
    Measurable (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) := by
  have h_eq : (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) =
      fun μ : ProbabilityMeasure ℝ => (∫⁻ ω, ((f ω : ℝ≥0) : ENNReal) ∂(μ : Measure ℝ)).toNNReal := by
    funext μ
    exact ProbabilityMeasure.toWeakDualBCNN_apply μ f
  rw [h_eq]
  have hf : Measurable (fun ω : ℝ => ((f ω : ℝ≥0) : ENNReal)) :=
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  exact ((Measure.measurable_lintegral hf).comp measurable_subtype_coe).ennreal_toNNReal

private lemma s_supp_support_measurable_and_null (τ : Measure (ProbabilityMeasure ℝ)) :
    let S_supp : Set (ProbabilityMeasure ℝ) := {ψ | (ψ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0}
    MeasurableSet (S_supp ∩ τ.support) ∧ τ (S_supp \ τ.support) = 0 := by
  intro S_supp
  have hS_supp_meas : MeasurableSet S_supp :=
    (Measure.measurable_coe measurableSet_Icc.compl |>.comp measurable_subtype_coe)
      (measurableSet_singleton 0)
  have h_comp : IsCompact S_supp := by
    have h_tight : IsCompact {μ : ProbabilityMeasure ℝ | ∀ (_ : ℕ), μ (Icc (-1 : ℝ) 1)ᶜ ≤ (0 : ℝ≥0)} :=
      isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
        (u := fun _ => (0 : ℝ≥0)) (K := fun _ => Icc (-1 : ℝ) 1)
        tendsto_const_nhds (fun _ => isCompact_Icc) (Or.inl inferInstance)
    have h_eq : S_supp = {μ : ProbabilityMeasure ℝ | ∀ (_ : ℕ), μ (Icc (-1 : ℝ) 1)ᶜ ≤ (0 : ℝ≥0)} := by
      ext μ
      simp only [mem_ofPred_eq, S_supp, forall_const, le_zero_iff]
      constructor
      · intro h
        rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        simpa using h
      · intro h
        have h' : ((μ (Icc (-1 : ℝ) 1)ᶜ : ℝ≥0) : ENNReal) = 0 := by simp [h]
        rwa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h'
    rw [h_eq]
    exact h_tight
  have : CompactSpace S_supp := isCompact_iff_compactSpace.mp h_comp
  have : SecondCountableTopology S_supp := inferInstance
  let good : Set (Set (ProbabilityMeasure ℝ)) :=
    {W | IsOpen W ∧ MeasurableSet W ∧ τ W = 0}
  have h_cover : ∀ ψ ∈ S_supp \ τ.support, ∃ W ∈ good, ψ ∈ W := by
    intro ψ ⟨_, hψ_not⟩
    rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hψ_not
    rcases hψ_not with ⟨s, hs_nhds, hs_null⟩
    rcases mem_nhds_iff.mp hs_nhds with ⟨U, hU_sub, hU_open, hψU⟩
    rcases basis_prob U hU_open hψU with ⟨I, V, hV_open, hψ_mem, hI_sub⟩
    let W : Set (ProbabilityMeasure ℝ) :=
      ⋂ f ∈ I, (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) ⁻¹' V f
    refine ⟨W, ⟨?_, ?_, ?_⟩, hψ_mem⟩
    · refine isOpen_biInter_finset fun f hf => ?_
      have h_cont : Continuous (fun μ : ProbabilityMeasure ℝ => μ.toWeakDualBCNN f) :=
        (FiniteMeasure.continuous_testAgainstNN_eval f).comp
          (ProbabilityMeasure.toFiniteMeasure_continuous (Ω := ℝ))
      exact (hV_open f hf).preimage h_cont
    · refine Finset.measurableSet_biInter I fun f hf => ?_
      exact (hV_open f hf).measurableSet.preimage (eval_measurable f)
    · exact measure_mono_null (hI_sub.trans hU_sub) (hs_null _ Subset.rfl)
  let good_sub : Set (Set S_supp) := {A | ∃ W ∈ good, A = Subtype.val ⁻¹' W}
  have h_sub_open : ∀ A ∈ good_sub, IsOpen A := by
    rintro A ⟨W, hW, rfl⟩
    exact hW.1.preimage continuous_subtype_val
  rcases TopologicalSpace.isOpen_sUnion_countable good_sub h_sub_open with ⟨T, hT_count, hT_sub, hT_eq⟩
  have h_cov_sub : (Subtype.val ⁻¹' (S_supp \ τ.support) : Set S_supp) ⊆ ⋃₀ T := by
    rw [hT_eq]
    intro ⟨ψ, hψ⟩ h_in
    rcases h_cover ψ h_in with ⟨W, hW, hψW⟩
    exact ⟨Subtype.val ⁻¹' W, ⟨W, hW, rfl⟩, hψW⟩
  choose W_of hW_of_mem hW_of_eq using fun A (hA : A ∈ T) => hT_sub hA
  have : Countable T := hT_count.to_subtype
  let U₀ : Set (ProbabilityMeasure ℝ) := ⋃ A : T, W_of A.1 A.2
  have hU₀_meas : MeasurableSet U₀ := MeasurableSet.iUnion fun A => (hW_of_mem A.1 A.2).2.1
  have hU₀_null : τ U₀ = 0 := measure_iUnion_null fun A => (hW_of_mem A.1 A.2).2.2
  have h_diff_eq : S_supp \ τ.support = S_supp ∩ U₀ := by
    ext ψ
    constructor
    · intro ⟨hψS, hψ_not⟩
      refine ⟨hψS, ?_⟩
      have h_mem : (⟨ψ, hψS⟩ : S_supp) ∈ ⋃₀ T := h_cov_sub ⟨hψS, hψ_not⟩
      rcases h_mem with ⟨A, hAT, hψA⟩
      refine mem_iUnion.mpr ⟨⟨A, hAT⟩, ?_⟩
      have h_eq := hW_of_eq A hAT
      rw [h_eq] at hψA
      exact hψA
    · intro ⟨hψS, hψU₀⟩
      refine ⟨hψS, ?_⟩
      intro hψ_supp
      rcases mem_iUnion.mp hψU₀ with ⟨A, hψW⟩
      have h_null := (hW_of_mem A.1 A.2).2.2
      have h_open := (hW_of_mem A.1 A.2).1
      have h_not : ψ ∉ τ.support := Measure.notMem_support_iff.mpr
        (Filter.eventually_smallSets.mpr ⟨W_of A.1 A.2, h_open.mem_nhds hψW,
          fun _ hu => measure_mono_null hu h_null⟩)
      exact h_not hψ_supp
  have h_int_eq : S_supp ∩ τ.support = S_supp \ U₀ := by
    ext ψ
    have := congr_arg (ψ ∈ ·) h_diff_eq
    simp only [mem_sdiff, mem_inter_iff] at this ⊢
    tauto
  rw [h_int_eq, h_diff_eq]
  exact ⟨hS_supp_meas.diff hU₀_meas, measure_mono_null inter_subset_right hU₀_null⟩

private instance : MeasurableSingletonClass (ProbabilityMeasure ℝ) := by
  refine ⟨fun ψ₀ => ?_⟩
  have h_eq : ({ψ₀} : Set (ProbabilityMeasure ℝ)) =
      ⋂ q : ℚ, (fun ψ : ProbabilityMeasure ℝ => (ψ : Measure ℝ) (Iic (q : ℝ))) ⁻¹'
        {(ψ₀ : Measure ℝ) (Iic (q : ℝ))} := by
    ext ψ
    simp only [mem_singleton_iff, mem_iInter, mem_preimage]
    constructor
    · rintro rfl q; rfl
    · intro hq
      apply Subtype.ext
      refine Measure.ext_of_Iic (ψ : Measure ℝ) (ψ₀ : Measure ℝ) fun a => ?_
      choose q hqa using fun n : ℕ =>
        exists_rat_btwn (lt_add_of_pos_right a (one_div_pos.mpr (Nat.cast_add_one_pos n)))
      let r : ℕ → ℚ := fun n => Nat.rec (q 0) (fun k rk => min rk (q (k + 1))) n
      have hr_antitone : Antitone (fun n : ℕ => Iic (Rat.cast (r n) : ℝ)) := by
        refine antitone_nat_of_succ_le fun n => ?_
        refine Iic_subset_Iic.mpr ?_
        have hle : r (n + 1) ≤ r n := min_le_left _ _
        exact_mod_cast hle
      have hr_gt : ∀ n, a < (Rat.cast (r n) : ℝ) := by
        intro n
        induction n with
        | zero => exact (hqa 0).1
        | succ k ih =>
          change a < (Rat.cast (min (r k) (q (k + 1))) : ℝ)
          rw [Rat.cast_min]
          exact lt_min ih (hqa (k + 1)).1
      have hr_le : ∀ n, (Rat.cast (r n) : ℝ) ≤ a + 1 / ((n : ℝ) + 1) := by
        intro n
        cases n with
        | zero => exact (hqa 0).2.le
        | succ k =>
          change (Rat.cast (min (r k) (q (k + 1))) : ℝ) ≤ _
          rw [Rat.cast_min]
          exact (min_le_right _ _).trans (hqa (k + 1)).2.le
      have h_inter : Iic a = ⋂ n : ℕ, Iic (Rat.cast (r n) : ℝ) := by
        ext x
        simp only [mem_iInter, mem_Iic]
        constructor
        · intro hx n; exact hx.trans (hr_gt n).le
        · intro hx
          by_contra hlt
          push Not at hlt
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          have h1 := hx N
          have h2 := hr_le N
          linarith
      have h1 : Filter.Tendsto (fun n : ℕ => (ψ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ)))
          Filter.atTop (nhds ((ψ : Measure ℝ) (⋂ n : ℕ, Iic (Rat.cast (r n) : ℝ)))) :=
        tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
          hr_antitone ⟨0, measure_ne_top _ _⟩
      have h2 : Filter.Tendsto (fun n : ℕ => (ψ₀ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ)))
          Filter.atTop (nhds ((ψ₀ : Measure ℝ) (⋂ n : ℕ, Iic (Rat.cast (r n) : ℝ)))) :=
        tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
          hr_antitone ⟨0, measure_ne_top _ _⟩
      have h_seq : (fun n : ℕ => (ψ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ))) =
          fun n : ℕ => (ψ₀ : Measure ℝ) (Iic (Rat.cast (r n) : ℝ)) := by
        funext n; exact hq (r n)
      rw [← h_inter] at h1 h2
      rw [h_seq] at h1
      exact tendsto_nhds_unique h1 h2
  rw [h_eq]
  refine MeasurableSet.iInter fun q => ?_
  exact (measurableSet_singleton _).preimage
    ((Measure.measurable_coe measurableSet_Iic).comp measurable_subtype_coe)

theorem solution (E : Env) (hE : E.Standing) (τ : Measure Posterior) (P : Set Posterior)
    (h : E.IsFeasibleOutcome τ P) :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ P ≤ E.value τ' P' := by
  classical
  rcases h with ⟨hτ, hP, htr⟩
  have : IsProbabilityMeasure τ := hτ.1
  have : IsProbabilityMeasure E.G := hE.G_prob
  have : IsProbabilityMeasure E.F := hE.F_prob
  let u₀ : ℝ → ℝ := stateSpace.indicator E.u
  have hu₀_meas : Measurable u₀ := hE.u_meas.indicator measurableSet_Icc
  have hu₀_bdd : ∃ C : ℝ, ∀ θ, |u₀ θ| ≤ C := by
    obtain ⟨Cu, hCu⟩ := hE.u_bdd
    refine ⟨max Cu 0, fun θ => ?_⟩
    by_cases hθ : θ ∈ stateSpace
    · simp only [u₀, indicator_of_mem hθ]; exact (hCu θ hθ).trans (le_max_left _ _)
    · simp only [u₀, indicator_of_notMem hθ, abs_zero]; exact le_max_right _ _
  let v₁ : ℝ → ℝ → ℝ := fun θ l => if θ ∈ stateSpace ∧ l ∈ E.Λ then E.v θ l else 0
  have hv₁_eq : Function.uncurry v₁ = (stateSpace ×ˢ E.Λ).indicator (Function.uncurry E.v) := by
    funext ⟨θ, l⟩
    by_cases hθ : θ ∈ stateSpace <;> by_cases hl : l ∈ E.Λ <;> simp [v₁, hθ, hl, mem_prod]
  have hv₁_meas : Measurable (Function.uncurry v₁) := by
    rw [hv₁_eq]
    exact hE.v_meas.indicator (measurableSet_Icc.prod hE.Λ_meas)
  obtain ⟨Cv0, hCv0⟩ := hE.v_bdd
  let Cv : ℝ := max Cv0 0
  have hv₁_bdd : ∀ θ l, |v₁ θ l| ≤ Cv := fun θ l => by
    by_cases h_mem : θ ∈ stateSpace ∧ l ∈ E.Λ
    · simp only [v₁, if_pos h_mem]; exact (hCv0 θ h_mem.1 l h_mem.2).trans (le_max_left _ _)
    · simp only [v₁, if_neg h_mem, abs_zero]; exact le_max_right _ _
  have hv₁_meas_theta : ∀ l, Measurable (fun θ => v₁ θ l) := fun l =>
    hv₁_meas.comp (measurable_id.prodMk measurable_const)
  let S_supp : Set Posterior := {ψ : Posterior | (ψ : Measure ℝ) stateSpaceᶜ = 0}
  have hS_supp_meas : MeasurableSet S_supp :=
    (Measure.measurable_coe measurableSet_Icc.compl |>.comp measurable_subtype_coe)
      (measurableSet_singleton 0)
  have hτ_S_supp : τ S_suppᶜ = 0 := by
    have h_int0 : ∫ ψ, (ψ : Measure ℝ).real stateSpaceᶜ ∂τ = 0 := by
      rw [hτ.2 stateSpaceᶜ measurableSet_Icc.compl, measureReal_def, hE.G_supp, ENNReal.toReal_zero]
    have h_meas : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real stateSpaceᶜ) :=
      ((Measure.measurable_coe measurableSet_Icc.compl).comp measurable_subtype_coe).ennreal_toReal
    have h_int_able : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real stateSpaceᶜ) τ := by
      refine Integrable.of_bound h_meas.aestronglyMeasurable 1 ?_
      filter_upwards with ψ
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) h_int_able).mp h_int0
    have h_eq : S_suppᶜ = {ψ : Posterior | (ψ : Measure ℝ).real stateSpaceᶜ ≠ 0} := by
      ext ψ
      simp only [mem_compl_iff, mem_ofPred_eq, S_supp, ne_eq, measureReal_def]
      constructor
      · intro h h0
        apply h
        have h_ne_top : (ψ : Measure ℝ) stateSpaceᶜ ≠ ⊤ := measure_ne_top _ _
        exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right h_ne_top
      · intro h h0
        apply h
        simp [h0]
    rw [h_eq]
    exact ae_iff.mp hae
  have hS_supp_meas_and_null := s_supp_support_measurable_and_null τ
  have hS_supp_real_meas : MeasurableSet (S_supp ∩ realizable τ) := hS_supp_meas_and_null.1
  have hτ_S_supp_real : τ (S_supp ∩ realizable τ)ᶜ = 0 := by
    have h_sub : (S_supp ∩ realizable τ)ᶜ ⊆ S_suppᶜ ∪ (S_supp \ realizable τ) := by
      intro ψ hψ
      by_cases hS : ψ ∈ S_supp
      · exact Or.inr ⟨hS, fun hr => hψ ⟨hS, hr⟩⟩
      · exact Or.inl hS
    exact measure_mono_null h_sub (measure_union_null hτ_S_supp hS_supp_meas_and_null.2)
  have h_mean_eq : ∀ ψ ∈ S_supp, meanPayoff E.u ψ = ∫ θ, u₀ θ ∂(ψ : Measure ℝ) := by
    intro ψ hψ
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun θ hθ => ?_) hψ
    by_contra h_in
    apply hθ
    dsimp only [u₀]
    rw [indicator_of_mem (notMem_compl_iff.mp h_in)]
  have h_gain_eq : ∀ ψ ∈ S_supp, ∀ l ∈ E.Λ,
      agentGain E.v l ψ = ∫ θ, v₁ θ l ∂(ψ : Measure ℝ) := by
    intro ψ hψ l hl
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun θ hθ => ?_) hψ
    by_contra h_in
    apply hθ
    dsimp only [v₁]
    rw [if_pos ⟨notMem_compl_iff.mp h_in, hl⟩]
  have h_accept_nn : ∀ ψ : Posterior, 0 ≤ acceptProb E ψ := fun _ => measureReal_nonneg
  let A : Posterior → Set ℝ := fun ψ => {l | l ∈ E.Λ ∧ 0 ≤ agentGain E.v l ψ}
  have hA_meas : ∀ ψ ∈ S_supp, MeasurableSet (A ψ) := by
    intro ψ hψ
    have h_eq : A ψ = E.Λ ∩ {l | 0 ≤ ∫ θ, v₁ θ l ∂(ψ : Measure ℝ)} := by
      ext l
      simp only [A, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hl, h0⟩; exact ⟨hl, (h_gain_eq ψ hψ l hl) ▸ h0⟩
      · rintro ⟨hl, h0⟩; exact ⟨hl, (h_gain_eq ψ hψ l hl).symm ▸ h0⟩
    rw [h_eq]
    have h_sm : StronglyMeasurable (fun l => ∫ θ, v₁ θ l ∂(ψ : Measure ℝ)) :=
      hv₁_meas.stronglyMeasurable.integral_prod_left
    exact hE.Λ_meas.inter (measurableSet_le measurable_const h_sm.measurable)
  have hA_up : ∀ ψ ∈ S_supp, ∀ {l₁ l₂}, l₁ ∈ A ψ → l₂ ∈ E.Λ → l₁ ≤ l₂ → l₂ ∈ A ψ := by
    intro ψ hψ l₁ l₂ ⟨hl₁, h0⟩ hl₂ hle
    refine ⟨hl₂, ?_⟩
    rw [h_gain_eq ψ hψ l₁ hl₁] at h0
    rw [h_gain_eq ψ hψ l₂ hl₂]
    refine h0.trans (integral_mono
      (integrable_bounded_of_prob (hv₁_meas_theta l₁) ⟨Cv, fun θ => hv₁_bdd θ l₁⟩)
      (integrable_bounded_of_prob (hv₁_meas_theta l₂) ⟨Cv, fun θ => hv₁_bdd θ l₂⟩)
      fun θ => ?_)
    by_cases hθ : θ ∈ stateSpace
    · simp only [v₁, if_pos (And.intro hθ hl₁), if_pos (And.intro hθ hl₂)]
      exact (hE.v_strictMono θ hθ).monotoneOn hl₁ hl₂ hle
    · dsimp only [v₁]
      rw [if_neg (fun h => hθ h.1), if_neg (fun h => hθ h.1)]
  let P₁ : Set Posterior := P ∩ (S_supp ∩ realizable τ) ∩ {ψ : Posterior | 0 < ∫ θ, u₀ θ ∂(ψ : Measure ℝ)}
  have hP₁_meas : MeasurableSet P₁ :=
    ((hP.inter hS_supp_real_meas).inter
      (measurableSet_lt measurable_const (measurable_integral_bounded hu₀_meas hu₀_bdd)))
  let G_post : Posterior := ⟨E.G, hE.G_prob⟩
  have dirac_supp_sub : ∀ x : Posterior, (Measure.dirac x).support ⊆ {x} := fun x y hy => by
    by_contra hne
    have ho : IsOpen ({x} : Set Posterior)ᶜ := isClosed_singleton.isOpen_compl
    have hm : MeasurableSet ({x} : Set Posterior)ᶜ := (measurableSet_singleton x).compl
    have h0 : Measure.dirac x ({x} : Set Posterior)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hm]
      simp
    have h_not : y ∉ (Measure.dirac x).support := Measure.notMem_support_iff.mpr
      (Filter.eventually_smallSets.mpr ⟨({x} : Set Posterior)ᶜ, ho.mem_nhds hne,
        fun _ hu => measure_mono_null hu h0⟩)
    exact h_not hy
  have trivial_outcome : E.value τ P ≤ 0 →
      ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
        E.value τ P ≤ E.value τ' P' := by
    intro h_le0
    refine ⟨Measure.dirac G_post, ∅, ⟨?_, MeasurableSet.empty, ?_⟩, ?_, ?_, ?_⟩
    · refine ⟨Measure.dirac.isProbabilityMeasure, fun B hB => ?_⟩
      rw [integral_dirac _ G_post]
      rfl
    · intro ψ _ ψt _
      simp [deviation, onPath]
    · refine (encard_mono (dirac_supp_sub G_post)).trans ?_
      simp
    · simp
    · simpa [Env.value, valueWith, onPath] using h_le0
  by_cases hτP₁ : τ P₁ = 0
  · apply trivial_outcome
    have h_ae0 : ∀ᵐ ψ ∂τ, onPath (meanPayoff E.u) (acceptProb E) P ψ ≤ 0 := by
      have h_good : ∀ᵐ ψ ∂τ, ψ ∈ S_supp ∩ realizable τ ∧ ψ ∉ P₁ := by
        refine Filter.Eventually.and ?_ ?_
        · rw [Filter.Eventually, mem_ae_iff]; exact hτ_S_supp_real
        · rw [Filter.Eventually, mem_ae_iff]
          convert hτP₁ using 2
          ext ψ; simp
      filter_upwards [h_good] with ψ ⟨⟨hψS, hψr⟩, hψnP₁⟩
      by_cases hψP : ψ ∈ P
      · rw [onPath, indicator_of_mem hψP]
        have hu_le : meanPayoff E.u ψ ≤ 0 := by
          by_contra h_pos
          push Not at h_pos
          rw [h_mean_eq ψ hψS] at h_pos
          exact hψnP₁ ⟨⟨hψP, ⟨hψS, hψr⟩⟩, h_pos⟩
        exact mul_nonpos_of_nonpos_of_nonneg hu_le (h_accept_nn ψ)
      · rw [onPath, indicator_of_notMem hψP]
    exact integral_nonpos_of_ae h_ae0
  · have hP₁_ne : P₁.Nonempty := by
      by_contra h_emp
      rw [not_nonempty_iff_eq_empty] at h_emp
      exact hτP₁ (by rw [h_emp, measure_empty])
    obtain ⟨ψ_ref, hψ_ref⟩ := hP₁_ne
    let qstar : ℝ := acceptProb E ψ_ref
    have h_qstar_eq : ∀ ψ ∈ P₁, acceptProb E ψ = qstar := by
      intro ψ hψ
      have hm_ψ : 0 < meanPayoff E.u ψ := by rw [h_mean_eq ψ hψ.1.2.1]; exact hψ.2
      have hm_ref : 0 < meanPayoff E.u ψ_ref := by rw [h_mean_eq ψ_ref hψ_ref.1.2.1]; exact hψ_ref.2
      have h1 := htr ψ hψ.1.2.2 ψ_ref hψ_ref.1.2.2
      have h2 := htr ψ_ref hψ_ref.1.2.2 ψ hψ.1.2.2
      dsimp only [deviation, onPath] at h1 h2
      rw [indicator_of_mem hψ.1.1, indicator_of_mem hψ_ref.1.1] at h1
      rw [indicator_of_mem hψ_ref.1.1, indicator_of_mem hψ.1.1] at h2
      have hle1 : acceptProb E ψ_ref ≤ acceptProb E ψ :=
        le_of_mul_le_mul_left ((le_max_right 0 _).trans h1) hm_ψ
      have hle2 : acceptProb E ψ ≤ acceptProb E ψ_ref :=
        le_of_mul_le_mul_left ((le_max_right 0 _).trans h2) hm_ref
      exact le_antisymm hle2 hle1
    have hqstar_nn : 0 ≤ qstar := h_accept_nn ψ_ref
    have h_val_le : E.value τ P ≤ qstar * ∫ ψ in P₁, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ := by
      have h_lhs_ae : ∀ᵐ ψ ∂τ, onPath (meanPayoff E.u) (acceptProb E) P ψ ≤
          P₁.indicator (fun ψ => qstar * ∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ψ := by
        have h_good : ∀ᵐ ψ ∂τ, ψ ∈ S_supp ∩ realizable τ := by
          rw [Filter.Eventually, mem_ae_iff]; exact hτ_S_supp_real
        filter_upwards [h_good] with ψ ⟨hψS, hψr⟩
        by_cases hψP₁ : ψ ∈ P₁
        · rw [onPath, indicator_of_mem hψP₁.1.1, indicator_of_mem hψP₁,
            h_qstar_eq ψ hψP₁, h_mean_eq ψ hψS, mul_comm]
        · rw [indicator_of_notMem hψP₁]
          by_cases hψP : ψ ∈ P
          · rw [onPath, indicator_of_mem hψP]
            have hu_le : meanPayoff E.u ψ ≤ 0 := by
              by_contra h_pos
              push Not at h_pos
              rw [h_mean_eq ψ hψS] at h_pos
              exact hψP₁ ⟨⟨hψP, ⟨hψS, hψr⟩⟩, h_pos⟩
            exact mul_nonpos_of_nonpos_of_nonneg hu_le (h_accept_nn ψ)
          · rw [onPath, indicator_of_notMem hψP]
      have h_int_u0 : Integrable (fun ψ : Posterior => ∫ θ, u₀ θ ∂(ψ : Measure ℝ)) τ := by
        let C := hu₀_bdd.choose
        have hC := hu₀_bdd.choose_spec
        refine Integrable.of_bound (measurable_integral_bounded hu₀_meas hu₀_bdd).aestronglyMeasurable C ?_
        filter_upwards with ψ
        rw [Real.norm_eq_abs]
        calc |∫ θ, u₀ θ ∂(ψ : Measure ℝ)|
            ≤ ∫ θ, |u₀ θ| ∂(ψ : Measure ℝ) := abs_integral_le_integral_abs
          _ ≤ ∫ _θ, C ∂(ψ : Measure ℝ) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const C) (Filter.Eventually.of_forall hC)
          _ = C := by simp
      have h_int_rhs : Integrable (P₁.indicator fun ψ : Posterior => qstar * ∫ θ, u₀ θ ∂(ψ : Measure ℝ)) τ :=
        (h_int_u0.const_mul qstar).indicator hP₁_meas
      by_cases h_lhs_int : Integrable (onPath (meanPayoff E.u) (acceptProb E) P) τ
      · calc E.value τ P
            = ∫ ψ, onPath (meanPayoff E.u) (acceptProb E) P ψ ∂τ := rfl
          _ ≤ ∫ ψ, P₁.indicator (fun ψ => qstar * ∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ψ ∂τ :=
            integral_mono_ae h_lhs_int h_int_rhs h_lhs_ae
          _ = qstar * ∫ ψ in P₁, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ := by
            rw [integral_indicator hP₁_meas, integral_const_mul]
      · rw [Env.value, valueWith, integral_undef h_lhs_int]
        refine mul_nonneg hqstar_nn ?_
        exact setIntegral_nonneg hP₁_meas fun ψ hψ => hψ.2.le
    rcases eq_or_lt_of_le hqstar_nn with hq0 | hq_pos
    · apply trivial_outcome
      simpa [← hq0] using h_val_le
    · have avg_supp : ∀ (S : Set Posterior), MeasurableSet S → ∀ (hS_pos : τ S ≠ 0),
          (avgPost τ S hS_pos inferInstance : Measure ℝ) stateSpaceᶜ = 0 := by
        intro S hS_meas hS_pos
        let ν : Posterior := avgPost τ S hS_pos inferInstance
        have h_int_zero : ∫ ψ in S, (ψ : Measure ℝ).real stateSpaceᶜ ∂τ = 0 := by
          have h_full : ∫ ψ, (ψ : Measure ℝ).real stateSpaceᶜ ∂τ = 0 := by
            rw [hτ.2 stateSpaceᶜ measurableSet_Icc.compl, measureReal_def, hE.G_supp, ENNReal.toReal_zero]
          have h_meas : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real stateSpaceᶜ) :=
            ((Measure.measurable_coe measurableSet_Icc.compl).comp measurable_subtype_coe).ennreal_toReal
          have h_int_able : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real stateSpaceᶜ) τ := by
            refine Integrable.of_bound h_meas.aestronglyMeasurable 1 ?_
            filter_upwards with ψ; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
          have hae := (integral_eq_zero_iff_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) h_int_able).mp h_full
          exact integral_eq_zero_of_ae (ae_restrict_of_ae hae)
        have h_ss_meas : MeasurableSet stateSpaceᶜ := measurableSet_Icc.compl
        have h_ind_eq : ∀ ψ : Posterior, (ψ : Measure ℝ).real stateSpaceᶜ =
            ∫ θ, (stateSpaceᶜ).indicator (fun _ => (1 : ℝ)) θ ∂(ψ : Measure ℝ) := by
          intro ψ
          rw [integral_indicator h_ss_meas, setIntegral_const, smul_eq_mul, mul_one]
        have h_ib := integral_bind_bounded hS_meas hS_pos
          (f := (stateSpaceᶜ).indicator (fun _ : ℝ => (1 : ℝ)))
          (measurable_const.indicator h_ss_meas)
          ⟨1, fun θ => by by_cases h : θ ∈ stateSpaceᶜ <;> simp [h]⟩
        have h_eq : (ν : Measure ℝ).real stateSpaceᶜ =
            (τ.real S)⁻¹ * ∫ ψ in S, (ψ : Measure ℝ).real stateSpaceᶜ ∂τ := by
          have h_congr : (∫ ψ in S, (ψ : Measure ℝ).real stateSpaceᶜ ∂τ) =
              ∫ ψ in S, ∫ θ, (stateSpaceᶜ).indicator (fun _ => (1 : ℝ)) θ ∂(ψ : Measure ℝ) ∂τ :=
            setIntegral_congr_fun hS_meas fun ψ _ => h_ind_eq ψ
          rw [h_ind_eq ν, h_congr]
          exact h_ib
        rw [h_int_zero, mul_zero] at h_eq
        have h_ne_top : (ν : Measure ℝ) stateSpaceᶜ ≠ ⊤ := measure_ne_top _ _
        exact (ENNReal.toReal_eq_zero_iff _).mp h_eq |>.resolve_right h_ne_top
      let ψ₁ : Posterior := avgPost τ P₁ hτP₁ inferInstance
      have hψ₁_supp : ψ₁ ∈ S_supp := avg_supp P₁ hP₁_meas hτP₁
      have hψ₁_mean : meanPayoff E.u ψ₁ =
          (τ.real P₁)⁻¹ * ∫ ψ in P₁, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ := by
        rw [h_mean_eq ψ₁ hψ₁_supp]
        exact integral_bind_bounded hP₁_meas hτP₁ hu₀_meas hu₀_bdd
      have h_int_u0_P1_pos : 0 < ∫ ψ in P₁, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ := by
        have h_int_u0 : IntegrableOn (fun ψ : Posterior => ∫ θ, u₀ θ ∂(ψ : Measure ℝ)) P₁ τ := by
          let C := hu₀_bdd.choose
          have hC := hu₀_bdd.choose_spec
          refine IntegrableOn.of_bound (measure_lt_top τ P₁)
            (measurable_integral_bounded hu₀_meas hu₀_bdd).aestronglyMeasurable (max C 0) ?_
          filter_upwards with ψ
          rw [Real.norm_eq_abs]
          calc |∫ θ, u₀ θ ∂(ψ : Measure ℝ)|
              ≤ ∫ θ, |u₀ θ| ∂(ψ : Measure ℝ) := abs_integral_le_integral_abs
            _ ≤ ∫ _θ, max C 0 ∂(ψ : Measure ℝ) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun θ => (hC θ).trans (le_max_left _ _))
            _ = max C 0 := by simp
        have h_nn : 0 ≤ ∫ ψ in P₁, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ :=
          setIntegral_nonneg hP₁_meas fun ψ hψ => hψ.2.le
        rcases eq_or_lt_of_le h_nn with h0 | hpos
        · exfalso
          have h_ae_nn : ∀ᵐ (ψ : Posterior) ∂(τ.restrict P₁), 0 ≤ ∫ θ, u₀ θ ∂(ψ : Measure ℝ) := by
            filter_upwards [ae_restrict_mem hP₁_meas] with ψ hψ; exact hψ.2.le
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae h_ae_nn h_int_u0).mp h0.symm
          have h_meas_f : Measurable (fun ψ : Posterior => ∫ θ, u₀ θ ∂(ψ : Measure ℝ)) :=
            measurable_integral_bounded hu₀_meas hu₀_bdd
          have hne0 : MeasurableSet {ψ : Posterior | ∫ θ, u₀ θ ∂(ψ : Measure ℝ) ≠ 0} :=
            (measurableSet_eq_fun h_meas_f measurable_const).compl
          have h_null : τ.restrict P₁ {ψ : Posterior | ∫ θ, u₀ θ ∂(ψ : Measure ℝ) ≠ 0} = 0 := ae_iff.mp hae0
          rw [Measure.restrict_apply hne0] at h_null
          have h_sub : P₁ ⊆ {ψ : Posterior | ∫ θ, u₀ θ ∂(ψ : Measure ℝ) ≠ 0} ∩ P₁ :=
            fun ψ hψ => ⟨ne_of_gt hψ.2, hψ⟩
          exact hτP₁ (measure_mono_null h_sub h_null)
        · exact hpos
      have hτP₁_pos : 0 < τ.real P₁ := ENNReal.toReal_pos hτP₁ (measure_ne_top τ P₁)
      have hψ₁_mean_pos : 0 < meanPayoff E.u ψ₁ := by
        rw [hψ₁_mean]
        exact mul_pos (inv_pos.mpr hτP₁_pos) h_int_u0_P1_pos
      have hqstar_le : qstar ≤ acceptProb E ψ₁ := by
        let I : Set ℝ := ⋂ ψ ∈ P₁, A ψ
        have hI_sub : I ⊆ A ψ₁ := by
          intro l hl
          have hl_mem : ∀ ψ ∈ P₁, l ∈ A ψ := fun ψ hψ => mem_iInter₂.mp hl ψ hψ
          have hlΛ : l ∈ E.Λ := (hl_mem ψ_ref hψ_ref).1
          refine ⟨hlΛ, ?_⟩
          rw [h_gain_eq ψ₁ hψ₁_supp l hlΛ]
          have h_ib := integral_bind_bounded hP₁_meas hτP₁ (hv₁_meas_theta l) ⟨Cv, fun θ => hv₁_bdd θ l⟩
          change ∫ θ, v₁ θ l ∂(ψ₁ : Measure ℝ) = _ at h_ib
          rw [h_ib]
          refine mul_nonneg (inv_nonneg.mpr hτP₁_pos.le) ?_
          refine setIntegral_nonneg hP₁_meas fun ψ hψ => ?_
          rw [← h_gain_eq ψ hψ.1.2.1 l hlΛ]
          exact (hl_mem ψ hψ).2
        have hA_comp : ∀ ψ ∈ P₁, ∀ ψ' ∈ P₁, A ψ ⊆ A ψ' ∨ A ψ' ⊆ A ψ := by
          intro ψ hψ ψ' hψ'
          by_cases hsub : A ψ ⊆ A ψ'
          · exact Or.inl hsub
          · refine Or.inr fun l₂ hl₂ => ?_
            rw [not_subset] at hsub
            rcases hsub with ⟨l₁, hl₁, hl₁_not⟩
            rcases le_total l₁ l₂ with hle | hle
            · exact hA_up ψ hψ.1.2.1 hl₁ hl₂.1 hle
            · exact False.elim (hl₁_not (hA_up ψ' hψ'.1.2.1 hl₂ hl₁.1 hle))
        have hA_ne : ∀ ψ ∈ P₁, (A ψ).Nonempty := by
          intro ψ hψ
          by_contra h_emp
          rw [not_nonempty_iff_eq_empty] at h_emp
          have h0 : acceptProb E ψ = 0 := by simp [acceptProb, A, h_emp]
          rw [h_qstar_eq ψ hψ] at h0
          linarith
        let φ : ℝ → ℝ := Real.arctan
        let s : Posterior → ℝ := fun ψ => sInf (φ '' A ψ)
        have hφ_lb : ∀ ψ, ∀ y ∈ φ '' A ψ, -(Real.pi / 2) ≤ y := by
          rintro ψ y ⟨x, _, rfl⟩
          exact (Real.neg_pi_div_two_lt_arctan x).le
        have hφ_ub : ∀ ψ, ∀ y ∈ φ '' A ψ, y ≤ Real.pi / 2 := by
          rintro ψ y ⟨x, _, rfl⟩
          exact (Real.arctan_lt_pi_div_two x).le
        have hs_le_pi : ∀ ψ ∈ P₁, s ψ ≤ Real.pi / 2 := by
          intro ψ hψ
          obtain ⟨x, hx⟩ := hA_ne ψ hψ
          exact (csInf_le ⟨-(Real.pi / 2), hφ_lb ψ⟩ (mem_image_of_mem φ hx)).trans
            (hφ_ub ψ _ (mem_image_of_mem φ hx))
        let S_sup : ℝ := sSup (s '' P₁)
        have hS_sup_ge : ∀ ψ ∈ P₁, s ψ ≤ S_sup := fun ψ hψ =>
          le_csSup ⟨Real.pi / 2, fun y ⟨ψ', _, hy⟩ => hy ▸ hs_le_pi ψ' ‹_›⟩ (mem_image_of_mem s hψ)
        have h_above_in_I : ∀ x ∈ E.Λ, S_sup < φ x → x ∈ I := by
          intro x hxΛ hx_gt
          refine mem_iInter₂.mpr fun ψ hψ => ?_
          have h_lt : s ψ < φ x := (hS_sup_ge ψ hψ).trans_lt hx_gt
          obtain ⟨y, ⟨z, hzA, rfl⟩, hy_lt⟩ := (csInf_lt_iff ⟨-(Real.pi / 2), hφ_lb ψ⟩
            ((hA_ne ψ hψ).image φ)).mp h_lt
          have hzx : z < x := Real.arctan_strictMono.lt_iff_lt.mp hy_lt
          exact hA_up ψ hψ.1.2.1 hzA hxΛ hzx.le
        have hq_le_I : qstar ≤ E.F.real I := by
          by_cases h_case : ∃ x₀ ∈ E.Λ, φ x₀ = S_sup ∧ x₀ ∉ I
          · rcases h_case with ⟨x₀, hx₀Λ, hx₀_eq, hx₀_not⟩
            have h_ex : ∃ ψ_star ∈ P₁, x₀ ∉ A ψ_star := by
              by_contra h_all
              push Not at h_all
              exact hx₀_not (mem_iInter₂.mpr h_all)
            rcases h_ex with ⟨ψ_star, hψ_star, hx₀_not_star⟩
            have h_sub : A ψ_star ⊆ I := by
              intro x hx
              have h_lt : x₀ < x := by
                by_contra h_le
                push Not at h_le
                exact hx₀_not_star (hA_up ψ_star hψ_star.1.2.1 hx hx₀Λ h_le)
              exact h_above_in_I x hx.1 (hx₀_eq ▸ Real.arctan_strictMono h_lt)
            calc qstar = E.F.real (A ψ_star) := (h_qstar_eq ψ_star hψ_star).symm
              _ ≤ E.F.real I := measureReal_mono h_sub
          · push Not at h_case
            have h_ex_seq : ∀ n : ℕ, ∃ ψ ∈ P₁, S_sup - 1 / ((n : ℝ) + 1) < s ψ := by
              intro n
              have hlt : S_sup - 1 / ((n : ℝ) + 1) < S_sup := by
                linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
              obtain ⟨y, ⟨ψ, hψP₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup ((show P₁.Nonempty from ⟨ψ_ref, hψ_ref⟩).image s) hlt
              exact ⟨ψ, hψP₁, hy⟩
            choose ψ_seq hψ_seq_mem hψ_seq_gt using h_ex_seq
            let C_seq : ℕ → Set ℝ := fun n => Nat.rec (A (ψ_seq 0)) (fun k ck => ck ∩ A (ψ_seq (k + 1))) n
            have hC_meas : ∀ n, MeasurableSet (C_seq n) := by
              intro n
              induction n with
              | zero => exact hA_meas (ψ_seq 0) (hψ_seq_mem 0).1.2.1
              | succ k ih => exact ih.inter (hA_meas (ψ_seq (k + 1)) (hψ_seq_mem (k + 1)).1.2.1)
            have hC_anti : Antitone C_seq := by
              refine antitone_nat_of_succ_le fun n => ?_
              exact inter_subset_left
            have hC_eq_A : ∀ n, ∃ k ≤ n, C_seq n = A (ψ_seq k) := by
              intro n
              induction n with
              | zero => exact ⟨0, le_rfl, rfl⟩
              | succ k ih =>
                rcases ih with ⟨j, hj_le, hj_eq⟩
                rcases hA_comp (ψ_seq j) (hψ_seq_mem j) (ψ_seq (k + 1)) (hψ_seq_mem (k + 1)) with hsub | hsub
                · refine ⟨j, hj_le.trans (Nat.le_succ k), ?_⟩
                  change C_seq k ∩ A (ψ_seq (k + 1)) = A (ψ_seq j)
                  rw [hj_eq, inter_eq_left.mpr hsub]
                · refine ⟨k + 1, le_rfl, ?_⟩
                  change C_seq k ∩ A (ψ_seq (k + 1)) = A (ψ_seq (k + 1))
                  rw [hj_eq, inter_eq_right.mpr hsub]
            have hC_sub : ∀ n, C_seq n ⊆ A (ψ_seq n) := by
              intro n
              cases n with
              | zero => exact Subset.rfl
              | succ k => exact inter_subset_right
            have hC_inter_sub : (⋂ n : ℕ, C_seq n) ⊆ I := by
              intro x hx
              have hx0 : x ∈ C_seq 0 := mem_iInter.mp hx 0
              have hxΛ : x ∈ E.Λ := hx0.1
              have hle_sup : S_sup ≤ φ x := by
                by_contra hlt
                push Not at hlt
                obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
                have hxN : x ∈ A (ψ_seq N) := hC_sub N (mem_iInter.mp hx N)
                have hs_le : s (ψ_seq N) ≤ φ x :=
                  csInf_le ⟨-(Real.pi / 2), hφ_lb (ψ_seq N)⟩ (mem_image_of_mem φ hxN)
                have hgt := hψ_seq_gt N
                linarith
              rcases eq_or_lt_of_le hle_sup with heq | hgt
              · exact h_case x hxΛ heq.symm
              · exact h_above_in_I x hxΛ hgt
            have h_meas_C : ∀ n : ℕ, E.F (C_seq n) = ENNReal.ofReal qstar := by
              intro n
              rcases hC_eq_A n with ⟨k, _, hk⟩
              rw [hk]
              have hq_k : E.F.real (A (ψ_seq k)) = qstar := h_qstar_eq (ψ_seq k) (hψ_seq_mem k)
              rw [← hq_k, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            have h_lim := tendsto_measure_iInter_atTop (μ := E.F) (fun n => (hC_meas n).nullMeasurableSet)
              hC_anti ⟨0, measure_ne_top _ _⟩
            have h_eq_fn : (⇑E.F ∘ C_seq) = fun _ => ENNReal.ofReal qstar := funext h_meas_C
            rw [h_eq_fn] at h_lim
            have h_F_inter : E.F (⋂ n : ℕ, C_seq n) = ENNReal.ofReal qstar :=
              tendsto_nhds_unique h_lim tendsto_const_nhds
            have h_real_inter : E.F.real (⋂ n : ℕ, C_seq n) = qstar := by
              rw [measureReal_def, h_F_inter, ENNReal.toReal_ofReal hqstar_nn]
            exact h_real_inter ▸ measureReal_mono hC_inter_sub
        exact hq_le_I.trans (measureReal_mono hI_sub)
      have hψ₁_accept_pos : 0 < acceptProb E ψ₁ := lt_of_lt_of_le hq_pos hqstar_le
      by_cases hτP₁c : τ P₁ᶜ = 0
      · refine ⟨Measure.dirac ψ₁, {ψ₁}, ⟨?_, measurableSet_singleton ψ₁, ?_⟩, ?_, ?_, ?_⟩
        · refine ⟨Measure.dirac.isProbabilityMeasure, fun B hB => ?_⟩
          have h_dirac_int : ∫ ψ, (ψ : Measure ℝ).real B ∂(Measure.dirac ψ₁) = (ψ₁ : Measure ℝ).real B := by
            rw [integral_dirac _ ψ₁]
          rw [h_dirac_int]
          have h_ind_eq : ∀ ψ : Posterior, (ψ : Measure ℝ).real B =
              ∫ θ, B.indicator (fun _ => (1 : ℝ)) θ ∂(ψ : Measure ℝ) := by
            intro ψ
            rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
          have h_ib := integral_bind_bounded hP₁_meas hτP₁
            (f := B.indicator (fun _ : ℝ => (1 : ℝ)))
            (measurable_const.indicator hB)
            ⟨1, fun θ => by by_cases h : θ ∈ B <;> simp [h]⟩
          have h_eq1 : (ψ₁ : Measure ℝ).real B =
              (τ.real P₁)⁻¹ * ∫ ψ in P₁, (ψ : Measure ℝ).real B ∂τ := by
            have h_congr : (∫ ψ in P₁, (ψ : Measure ℝ).real B ∂τ) =
                ∫ ψ in P₁, ∫ θ, B.indicator (fun _ => (1 : ℝ)) θ ∂(ψ : Measure ℝ) ∂τ :=
              setIntegral_congr_fun hP₁_meas fun ψ _ => h_ind_eq ψ
            rw [h_ind_eq ψ₁, h_congr]
            exact h_ib
          have h_τP₁_1 : τ.real P₁ = 1 := by
            have h_sum : τ P₁ + τ P₁ᶜ = 1 := by
              rw [measure_add_measure_compl hP₁_meas, measure_univ]
            rw [hτP₁c, add_zero] at h_sum
            simp [measureReal_def, h_sum]
          have h_int_c : ∫ ψ in P₁ᶜ, (ψ : Measure ℝ).real B ∂τ = 0 := by
            rw [Measure.restrict_eq_zero.mpr hτP₁c, integral_zero_measure]
          have h_meas_B : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real B) :=
            ((Measure.measurable_coe hB).comp measurable_subtype_coe).ennreal_toReal
          have h_int_B : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) τ := by
            refine Integrable.of_bound h_meas_B.aestronglyMeasurable 1 ?_
            filter_upwards with ψ; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
          have h_split := integral_add_compl hP₁_meas h_int_B
          rw [h_int_c, add_zero, hτ.2 B hB] at h_split
          rw [h_eq1, h_τP₁_1, inv_one, one_mul, h_split]
        · intro ψ hψ ψt hψt
          have h1 : ψ = ψ₁ := dirac_supp_sub ψ₁ hψ
          have h2 : ψt = ψ₁ := dirac_supp_sub ψ₁ hψt
          subst h1 h2
          simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁)]
          exact max_le (mul_nonneg hψ₁_mean_pos.le hψ₁_accept_pos.le) le_rfl
        · refine (encard_mono (dirac_supp_sub ψ₁)).trans ?_
          simp
        · refine (encard_mono inter_subset_left).trans ?_
          simp
        · have h_val_new : E.value (Measure.dirac ψ₁) {ψ₁} = meanPayoff E.u ψ₁ * acceptProb E ψ₁ := by
            dsimp only [Env.value, valueWith]
            rw [integral_dirac _ ψ₁, onPath, indicator_of_mem (mem_singleton ψ₁)]
          have h_τP₁_1 : τ.real P₁ = 1 := by
            have h_sum : τ P₁ + τ P₁ᶜ = 1 := by rw [measure_add_measure_compl hP₁_meas, measure_univ]
            rw [hτP₁c, add_zero] at h_sum
            simp [measureReal_def, h_sum]
          rw [h_val_new]
          calc E.value τ P ≤ qstar * ∫ ψ in P₁, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ := h_val_le
            _ = meanPayoff E.u ψ₁ * qstar := by rw [hψ₁_mean, h_τP₁_1, inv_one, one_mul, mul_comm]
            _ ≤ meanPayoff E.u ψ₁ * acceptProb E ψ₁ := mul_le_mul_of_nonneg_left hqstar_le hψ₁_mean_pos.le
      · let ψ₀ : Posterior := avgPost τ P₁ᶜ hτP₁c inferInstance
        have hψ₀_supp : ψ₀ ∈ S_supp := avg_supp P₁ᶜ hP₁_meas.compl hτP₁c
        have hψ₀_mean : meanPayoff E.u ψ₀ =
            (τ.real P₁ᶜ)⁻¹ * ∫ ψ in P₁ᶜ, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ := by
          rw [h_mean_eq ψ₀ hψ₀_supp]
          exact integral_bind_bounded hP₁_meas.compl hτP₁c hu₀_meas hu₀_bdd
        have hψ₀_mean_nonpos : meanPayoff E.u ψ₀ ≤ 0 := by
          rw [hψ₀_mean]
          refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
          have h_ae_le0 : ∀ᵐ (ψ : Posterior) ∂(τ.restrict P₁ᶜ), ∫ θ, u₀ θ ∂(ψ : Measure ℝ) ≤ 0 := by
            have h_good : ∀ᵐ (ψ : Posterior) ∂(τ.restrict P₁ᶜ), ψ ∈ P₁ᶜ ∧ ψ ∈ S_supp ∩ realizable τ :=
              Filter.Eventually.and (ae_restrict_mem hP₁_meas.compl)
                (ae_restrict_of_ae (by rw [Filter.Eventually, mem_ae_iff]; exact hτ_S_supp_real))
            filter_upwards [h_good] with ψ ⟨hψnP₁, hψS, hψr⟩
            rw [← h_mean_eq ψ hψS]
            by_cases hψP : ψ ∈ P
            · by_contra h_pos; push Not at h_pos
              rw [h_mean_eq ψ hψS] at h_pos
              exact hψnP₁ ⟨⟨hψP, ⟨hψS, hψr⟩⟩, h_pos⟩
            · have h_dev := htr ψ hψr ψ_ref hψ_ref.1.2.2
              dsimp only [deviation, onPath] at h_dev
              rw [indicator_of_notMem hψP, indicator_of_mem hψ_ref.1.1] at h_dev
              have h_mul_le0 : meanPayoff E.u ψ * qstar ≤ 0 := (le_max_right 0 _).trans h_dev
              exact nonpos_of_mul_nonpos_left h_mul_le0 hq_pos
          exact integral_nonpos_of_ae h_ae_le0
        let τ' : Measure Posterior := τ P₁ • Measure.dirac ψ₁ + τ P₁ᶜ • Measure.dirac ψ₀
        have hτ'_prob : IsProbabilityMeasure τ' := by
          refine ⟨?_⟩
          simp only [τ', Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
          rw [measure_add_measure_compl hP₁_meas, measure_univ]
        have hτ'_supp : realizable τ' ⊆ ({ψ₁, ψ₀} : Set Posterior) := by
          intro ψ hψ
          by_contra h_not
          have h_closed : IsClosed ({ψ₁, ψ₀} : Set Posterior) :=
            isClosed_singleton.union isClosed_singleton
          have h_open : IsOpen ({ψ₁, ψ₀} : Set Posterior)ᶜ := h_closed.isOpen_compl
          have h_meas : MeasurableSet ({ψ₁, ψ₀} : Set Posterior)ᶜ :=
            ((measurableSet_singleton ψ₁).union (measurableSet_singleton ψ₀)).compl
          have h_zero : τ' ({ψ₁, ψ₀} : Set Posterior)ᶜ = 0 := by
            have h1 : ψ₁ ∉ ({ψ₁, ψ₀} : Set Posterior)ᶜ := fun h => h (Or.inl rfl)
            have h2 : ψ₀ ∉ ({ψ₁, ψ₀} : Set Posterior)ᶜ := fun h => h (Or.inr rfl)
            simp [τ', Measure.dirac_apply' _ h_meas, h1, h2]
          have h_not_supp : ψ ∉ τ'.support := Measure.notMem_support_iff.mpr
            (Filter.eventually_smallSets.mpr ⟨({ψ₁, ψ₀} : Set Posterior)ᶜ, h_open.mem_nhds h_not,
              fun _ hu => measure_mono_null hu h_zero⟩)
          exact h_not_supp hψ
        refine ⟨τ', {ψ₁}, ⟨?_, measurableSet_singleton ψ₁, ?_⟩, ?_, ?_, ?_⟩
        · refine ⟨hτ'_prob, fun B hB => ?_⟩
          have h_int_B : ∫ ψ, (ψ : Measure ℝ).real B ∂τ' =
              τ.real P₁ * (ψ₁ : Measure ℝ).real B + τ.real P₁ᶜ * (ψ₀ : Measure ℝ).real B := by
            have h_meas_B : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real B) :=
              ((Measure.measurable_coe hB).comp measurable_subtype_coe).ennreal_toReal
            have h_bd : ∀ (μ : Measure Posterior), [IsFiniteMeasure μ] →
                Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) μ := by
              intro μ _
              refine Integrable.of_bound h_meas_B.aestronglyMeasurable 1 ?_
              filter_upwards with ψ; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
            have : IsFiniteMeasure (τ P₁ • Measure.dirac ψ₁) :=
              ⟨by simp [measure_lt_top]⟩
            have : IsFiniteMeasure (τ P₁ᶜ • Measure.dirac ψ₀) :=
              ⟨by simp [measure_lt_top]⟩
            rw [integral_add_measure (h_bd _) (h_bd _),
              integral_smul_measure, integral_smul_measure,
              integral_dirac _ ψ₁, integral_dirac _ ψ₀, smul_eq_mul, smul_eq_mul]
            rfl
          have h_ind_eq : ∀ ψ : Posterior, (ψ : Measure ℝ).real B =
              ∫ θ, B.indicator (fun _ => (1 : ℝ)) θ ∂(ψ : Measure ℝ) := by
            intro ψ
            rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
          have h_ib1 := integral_bind_bounded hP₁_meas hτP₁
            (f := B.indicator (fun _ : ℝ => (1 : ℝ)))
            (measurable_const.indicator hB)
            ⟨1, fun θ => by by_cases h : θ ∈ B <;> simp [h]⟩
          have h_ib0 := integral_bind_bounded hP₁_meas.compl hτP₁c
            (f := B.indicator (fun _ : ℝ => (1 : ℝ)))
            (measurable_const.indicator hB)
            ⟨1, fun θ => by by_cases h : θ ∈ B <;> simp [h]⟩
          have h_eq1 : (ψ₁ : Measure ℝ).real B =
              (τ.real P₁)⁻¹ * ∫ ψ in P₁, (ψ : Measure ℝ).real B ∂τ := by
            have h_congr : (∫ ψ in P₁, (ψ : Measure ℝ).real B ∂τ) =
                ∫ ψ in P₁, ∫ θ, B.indicator (fun _ => (1 : ℝ)) θ ∂(ψ : Measure ℝ) ∂τ :=
              setIntegral_congr_fun hP₁_meas fun ψ _ => h_ind_eq ψ
            rw [h_ind_eq ψ₁, h_congr]
            exact h_ib1
          have h_eq0 : (ψ₀ : Measure ℝ).real B =
              (τ.real P₁ᶜ)⁻¹ * ∫ ψ in P₁ᶜ, (ψ : Measure ℝ).real B ∂τ := by
            have h_congr : (∫ ψ in P₁ᶜ, (ψ : Measure ℝ).real B ∂τ) =
                ∫ ψ in P₁ᶜ, ∫ θ, B.indicator (fun _ => (1 : ℝ)) θ ∂(ψ : Measure ℝ) ∂τ :=
              setIntegral_congr_fun hP₁_meas.compl fun ψ _ => h_ind_eq ψ
            rw [h_ind_eq ψ₀, h_congr]
            exact h_ib0
          have hτP₁c_pos : 0 < τ.real P₁ᶜ := ENNReal.toReal_pos hτP₁c (measure_ne_top τ P₁ᶜ)
          have h_meas_B : Measurable (fun ψ : Posterior => (ψ : Measure ℝ).real B) :=
            ((Measure.measurable_coe hB).comp measurable_subtype_coe).ennreal_toReal
          have h_int_B_τ : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) τ := by
            refine Integrable.of_bound h_meas_B.aestronglyMeasurable 1 ?_
            filter_upwards with ψ; rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
          rw [h_int_B, h_eq1, h_eq0]
          have h1 : τ.real P₁ * ((τ.real P₁)⁻¹ * ∫ ψ in P₁, (ψ : Measure ℝ).real B ∂τ) =
              ∫ ψ in P₁, (ψ : Measure ℝ).real B ∂τ := by field_simp [hτP₁_pos.ne']
          have h0 : τ.real P₁ᶜ * ((τ.real P₁ᶜ)⁻¹ * ∫ ψ in P₁ᶜ, (ψ : Measure ℝ).real B ∂τ) =
              ∫ ψ in P₁ᶜ, (ψ : Measure ℝ).real B ∂τ := by field_simp [hτP₁c_pos.ne']
          rw [h1, h0, integral_add_compl hP₁_meas h_int_B_τ, hτ.2 B hB]
        · intro ψ hψ ψt hψt
          have hψ_mem := hτ'_supp hψ
          have hψt_mem := hτ'_supp hψt
          rcases hψ_mem with rfl | rfl <;> rcases hψt_mem with rfl | rfl
          · simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁)]
            exact max_le (mul_nonneg hψ₁_mean_pos.le hψ₁_accept_pos.le) le_rfl
          · simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁)]
            by_cases heq : ψ₀ = ψ₁
            · rw [heq] at *
              simp only [indicator_of_mem (mem_singleton ψ₁)]
              exact max_le (mul_nonneg hψ₁_mean_pos.le hψ₁_accept_pos.le) le_rfl
            · rw [indicator_of_notMem (fun h => heq (mem_singleton_iff.mp h)), mul_zero, max_self]
              exact mul_nonneg hψ₁_mean_pos.le hψ₁_accept_pos.le
          · have hne : ψ₀ ≠ ψ₁ := fun h => by rw [h] at hψ₀_mean_nonpos; linarith
            simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ₁),
              indicator_of_notMem (fun h => hne (mem_singleton_iff.mp h))]
            exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg hψ₀_mean_nonpos hψ₁_accept_pos.le)
          · by_cases heq : ψ₀ = ψ₁
            · rw [heq] at hψ₀_mean_nonpos; linarith
            · simp only [deviation, onPath, indicator_of_notMem (fun h => heq (mem_singleton_iff.mp h)),
                mul_zero, max_self, le_rfl]
        · have h_union : ({ψ₁, ψ₀} : Set Posterior) = {ψ₁} ∪ {ψ₀} := rfl
          calc (realizable τ').encard ≤ ({ψ₁, ψ₀} : Set Posterior).encard := encard_mono hτ'_supp
            _ = ({ψ₁} ∪ {ψ₀} : Set Posterior).encard := by rw [h_union]
            _ ≤ ({ψ₁} : Set Posterior).encard + ({ψ₀} : Set Posterior).encard := encard_union_le _ _
            _ = 1 + 1 := by rw [encard_singleton, encard_singleton]
            _ = 2 := rfl
        · calc ({ψ₁} ∩ realizable τ').encard ≤ ({ψ₁} : Set Posterior).encard := encard_mono inter_subset_left
            _ = 1 := encard_singleton ψ₁
        · have h_val_new : E.value τ' {ψ₁} = τ.real P₁ * (meanPayoff E.u ψ₁ * acceptProb E ψ₁) := by
            dsimp only [Env.value, valueWith]
            have h_eq_ind : onPath (meanPayoff E.u) (acceptProb E) {ψ₁} =
                ({ψ₁} : Set Posterior).indicator (fun _ => meanPayoff E.u ψ₁ * acceptProb E ψ₁) := by
              ext ψ
              by_cases hψ : ψ = ψ₁ <;> simp [onPath, hψ]
            have h_int_d : ∀ (μ : Measure Posterior), [IsFiniteMeasure μ] →
                Integrable (onPath (meanPayoff E.u) (acceptProb E) {ψ₁}) μ := by
              intro μ _
              refine Integrable.of_bound ?_ |meanPayoff E.u ψ₁ * acceptProb E ψ₁| ?_
              · rw [h_eq_ind]
                exact (measurable_const.indicator (measurableSet_singleton ψ₁)).aestronglyMeasurable
              · filter_upwards with ψ
                by_cases hψ : ψ = ψ₁
                · subst hψ; simp [onPath, Real.norm_eq_abs]
                · simp [onPath, hψ]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
            have : IsFiniteMeasure (τ P₁ • Measure.dirac ψ₁) :=
              ⟨by simp [measure_lt_top]⟩
            have : IsFiniteMeasure (τ P₁ᶜ • Measure.dirac ψ₀) :=
              ⟨by simp [measure_lt_top]⟩
            rw [integral_add_measure (h_int_d _) (h_int_d _),
              integral_smul_measure, integral_smul_measure,
              integral_dirac _ ψ₁, integral_dirac _ ψ₀, smul_eq_mul, smul_eq_mul]
            have hne : ψ₀ ≠ ψ₁ := fun h => by rw [h] at hψ₀_mean_nonpos; linarith
            simp only [onPath, indicator_of_mem (mem_singleton ψ₁),
              indicator_of_notMem (fun h => hne (mem_singleton_iff.mp h)), mul_zero, add_zero]
            rfl
          rw [h_val_new]
          calc E.value τ P ≤ qstar * ∫ ψ in P₁, (∫ θ, u₀ θ ∂(ψ : Measure ℝ)) ∂τ := h_val_le
            _ = τ.real P₁ * (meanPayoff E.u ψ₁ * qstar) := by
              rw [hψ₁_mean]
              field_simp [hτP₁_pos.ne']
            _ ≤ τ.real P₁ * (meanPayoff E.u ψ₁ * acceptProb E ψ₁) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqstar_le hψ₁_mean_pos.le) hτP₁_pos.le
