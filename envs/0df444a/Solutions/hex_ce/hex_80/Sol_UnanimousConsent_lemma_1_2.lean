-- Prove2me | solution 2 for UnanimousConsent.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:46:47.751341+00:00
-- url     : https://prove2.me/submissions/80647e36-e301-457d-b21b-6de42eb56b8e

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_c6.hex_62.Def_UnanimousConsent_P1P2

open MeasureTheory Set UnanimousConsent

private lemma integrableOn_stateSpace_of_bounded {G : Measure ℝ} [IsFiniteMeasure G]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    IntegrableOn f stateSpace G := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine IntegrableOn.of_bound (measure_lt_top G stateSpace) hf_meas.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  exact hC θ hθ

private lemma noAtoms_of_absCont_volume {G : Measure ℝ} (hG : G ≪ volume) :
    NullSingletonClass G := by
  refine ⟨fun x => hG ?_⟩
  simp

private lemma continuous_real_Iic {G : Measure ℝ} [IsFiniteMeasure G] [NullSingletonClass G] :
    Continuous (fun t : ℝ => G.real (Iic t)) := by
  have hmono : Monotone (fun t : ℝ => G.real (Iic t)) :=
    fun a b hab => measureReal_mono (Iic_subset_Iic.mpr hab)
  rw [continuous_iff_continuousAt]
  intro t₀
  have hr : Filter.Tendsto (fun n : ℕ => G.real (Iic (t₀ + 1 / (n + 1 : ℝ)))) Filter.atTop
      (nhds (G.real (Iic t₀))) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top G _)).comp ?_
    have h_inter : Iic t₀ = ⋂ n : ℕ, Iic (t₀ + 1 / (n + 1 : ℝ)) := by
      ext x
      simp only [mem_iInter, mem_Iic]
      refine ⟨fun h n => by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity], fun h => ?_⟩
      have hlim : Filter.Tendsto (fun n : ℕ => t₀ + 1 / (n + 1 : ℝ)) Filter.atTop (nhds (t₀ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hlim
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall h)
    rw [h_inter]
    exact tendsto_measure_iInter_atTop (fun n => nullMeasurableSet_Iic)
      (fun m n hmn => Iic_subset_Iic.mpr (by gcongr)) ⟨0, measure_ne_top G _⟩
  have hl : Filter.Tendsto (fun n : ℕ => G.real (Iic (t₀ - 1 / (n + 1 : ℝ)))) Filter.atTop
      (nhds (G.real (Iic t₀))) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top G _)).comp ?_
    have h_eq : G (Iic t₀) = G (Iio t₀) := by
      refine le_antisymm ?_ (measure_mono Iio_subset_Iic_self)
      calc G (Iic t₀) ≤ G (Iio t₀ ∪ {t₀}) := measure_mono (fun x (hx : x ≤ t₀) => hx.lt_or_eq)
        _ ≤ G (Iio t₀) + G {t₀} := measure_union_le _ _
        _ = G (Iio t₀) := by simp [measure_singleton]
    have h_union : Iio t₀ = ⋃ n : ℕ, Iic (t₀ - 1 / (n + 1 : ℝ)) := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    rw [h_eq, h_union]
    exact tendsto_measure_iUnion_atTop (fun m n hmn => Iic_subset_Iic.mpr (by gcongr))
  refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
  · dsimp only [ContinuousWithinAt]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl ε hε
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun t ht hdt => ?_⟩
    have ht' : t ≤ t₀ := le_of_lt ht
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht')] at hdt
    have h1 := hmono (show t₀ - 1 / (N + 1 : ℝ) ≤ t by linarith)
    have h2 := hmono ht'
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hN'
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith
  · dsimp only [ContinuousWithinAt]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr ε hε
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun t ht hdt => ?_⟩
    have ht' : t₀ ≤ t := le_of_lt ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht')] at hdt
    have h1 := hmono ht'
    have h2 := hmono (show t ≤ t₀ + 1 / (N + 1 : ℝ) by linarith)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hN'
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith

private lemma exists_subset_integral_eq_zero {G : Measure ℝ} [IsFiniteMeasure G] [NullSingletonClass G]
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C)
    {X Y : Set ℝ} (hX_meas : MeasurableSet X) (hY_meas : MeasurableSet Y)
    (hX_sub : X ⊆ stateSpace) (hY_sub : Y ⊆ stateSpace) (hXY : Disjoint X Y)
    (h_opp : (∫ θ in X, v θ ∂G ≤ 0 ∧ 0 ≤ ∫ θ in X ∪ Y, v θ ∂G) ∨
             (∫ θ in X ∪ Y, v θ ∂G ≤ 0 ∧ 0 ≤ ∫ θ in X, v θ ∂G)) :
    ∃ A : Set ℝ, MeasurableSet A ∧ X ⊆ A ∧ A ⊆ X ∪ Y ∧ ∫ θ in A, v θ ∂G = 0 := by
  obtain ⟨C, hC⟩ := hv_bdd
  have hC_nn : 0 ≤ C := by
    have := hC 0 (by norm_num [stateSpace])
    linarith [abs_nonneg (v 0)]
  have hv_int : IntegrableOn v stateSpace G := integrableOn_stateSpace_of_bounded hv_meas ⟨C, hC⟩
  let g : ℝ → ℝ := fun t => ∫ θ in X ∪ (Y ∩ Iic t), v θ ∂G
  have hg_cont : Continuous g := by
    have h_cdf : Continuous (fun t : ℝ => G.real (Iic t)) := continuous_real_Iic
    refine Metric.continuous_iff.mpr fun t₀ ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp h_cdf t₀ (ε / (C + 1)) (by positivity)
    refine ⟨δ, hδ_pos, fun {t} ht => ?_⟩
    have hdiff : ∀ a b : ℝ, a ≤ b → |g b - g a| ≤ C * (G.real (Iic b) - G.real (Iic a)) := by
      intro a b hab
      have h_eq1 : g a = ∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic a, v θ ∂G :=
        setIntegral_union (hXY.mono_right inter_subset_left) (hY_meas.inter measurableSet_Iic)
          (hv_int.mono_set hX_sub) (hv_int.mono_set (inter_subset_left.trans hY_sub))
      have h_eq2 : g b = ∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic b, v θ ∂G :=
        setIntegral_union (hXY.mono_right inter_subset_left) (hY_meas.inter measurableSet_Iic)
          (hv_int.mono_set hX_sub) (hv_int.mono_set (inter_subset_left.trans hY_sub))
      have h_split : Y ∩ Iic b = (Y ∩ Iic a) ∪ (Y ∩ Ioc a b) := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioc]
        constructor
        · rintro ⟨hxY, hxb⟩
          rcases le_or_gt x a with hxa | hxa
          · exact Or.inl ⟨hxY, hxa⟩
          · exact Or.inr ⟨hxY, hxa, hxb⟩
        · rintro (⟨hxY, hxa⟩ | ⟨hxY, _, hxb⟩)
          · exact ⟨hxY, hxa.trans hab⟩
          · exact ⟨hxY, hxb⟩
      have h_disj : Disjoint (Y ∩ Iic a) (Y ∩ Ioc a b) := by
        rw [disjoint_left]
        rintro x ⟨_, hxa⟩ ⟨_, hxa', _⟩
        exact hxa'.not_ge hxa
      have h_eq3 : ∫ θ in Y ∩ Iic b, v θ ∂G =
          ∫ θ in Y ∩ Iic a, v θ ∂G + ∫ θ in Y ∩ Ioc a b, v θ ∂G := by
        rw [h_split]
        exact setIntegral_union h_disj (hY_meas.inter measurableSet_Ioc)
          (hv_int.mono_set (inter_subset_left.trans hY_sub))
          (hv_int.mono_set (inter_subset_left.trans hY_sub))
      rw [h_eq2, h_eq1, h_eq3]
      have hsub_eq : (∫ θ in X, v θ ∂G + (∫ θ in Y ∩ Iic a, v θ ∂G + ∫ θ in Y ∩ Ioc a b, v θ ∂G)) -
          (∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic a, v θ ∂G) = ∫ θ in Y ∩ Ioc a b, v θ ∂G := by ring
      rw [hsub_eq]
      have h_bound : ‖∫ θ in Y ∩ Ioc a b, v θ ∂G‖ ≤ C * G.real (Y ∩ Ioc a b) := by
        refine norm_setIntegral_le_of_norm_le_const (measure_lt_top G _) fun θ hθ => ?_
        rw [Real.norm_eq_abs]
        exact hC θ (hY_sub hθ.1)
      have h_mono : G.real (Y ∩ Ioc a b) ≤ G.real (Ioc a b) :=
        measureReal_mono inter_subset_right
      have h_ioc : G.real (Ioc a b) = G.real (Iic b) - G.real (Iic a) := by
        have h_u : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
        have h_d : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
        have := measureReal_union h_d measurableSet_Ioc (measure_ne_top G _) (measure_ne_top G _)
        rw [← h_u] at this
        linarith
      rw [Real.norm_eq_abs] at h_bound
      calc |∫ θ in Y ∩ Ioc a b, v θ ∂G| ≤ C * G.real (Y ∩ Ioc a b) := h_bound
        _ ≤ C * G.real (Ioc a b) := by gcongr
        _ = C * (G.real (Iic b) - G.real (Iic a)) := by rw [h_ioc]
    have h_cdf_bound := hδ t ht
    rw [Real.dist_eq] at h_cdf_bound ⊢
    rcases le_total t₀ t with hle | hle
    · have h1 := hdiff t₀ t hle
      have h2 : G.real (Iic t) - G.real (Iic t₀) ≤ |G.real (Iic t) - G.real (Iic t₀)| := le_abs_self _
      calc |g t - g t₀| ≤ C * (G.real (Iic t) - G.real (Iic t₀)) := h1
        _ ≤ C * |G.real (Iic t) - G.real (Iic t₀)| := by gcongr
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h_cdf_bound.le hC_nn
        _ < ε := by
          have : C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
          rw [this]
          have : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact mul_lt_of_lt_one_left hε this
    · have h1 := hdiff t t₀ hle
      rw [abs_sub_comm]
      have h2 : G.real (Iic t₀) - G.real (Iic t) ≤ |G.real (Iic t) - G.real (Iic t₀)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      calc |g t₀ - g t| ≤ C * (G.real (Iic t₀) - G.real (Iic t)) := h1
        _ ≤ C * |G.real (Iic t) - G.real (Iic t₀)| := by gcongr
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h_cdf_bound.le hC_nn
        _ < ε := by
          have : C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
          rw [this]
          have : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact mul_lt_of_lt_one_left hε this
  have hg_neg1 : g (-1) = ∫ θ in X, v θ ∂G := by
    have h_null : G (Y ∩ Iic (-1)) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (measure_singleton (-1))
      have hx1 : -1 ≤ x := (hY_sub hx.1).1
      have hx2 : x ≤ -1 := hx.2
      exact mem_singleton_iff.mpr (le_antisymm hx2 hx1)
    have h_split : g (-1) = ∫ θ in X, v θ ∂G + ∫ θ in Y ∩ Iic (-1), v θ ∂G :=
      setIntegral_union (hXY.mono_right inter_subset_left) (hY_meas.inter measurableSet_Iic)
        (hv_int.mono_set hX_sub) (hv_int.mono_set (inter_subset_left.trans hY_sub))
    rw [h_split, Measure.restrict_eq_zero.mpr h_null, integral_zero_measure, add_zero]
  have hg_pos1 : g 1 = ∫ θ in X ∪ Y, v θ ∂G := by
    have h_eq : Y ∩ Iic 1 = Y := by
      ext x
      simp only [mem_inter_iff, mem_Iic, and_iff_left_iff_imp]
      intro hx
      exact (hY_sub hx).2
    dsimp only [g]
    rw [h_eq]
  have h0_mem : (0 : ℝ) ∈ Icc (g (-1)) (g 1) ∨ (0 : ℝ) ∈ Icc (g 1) (g (-1)) := by
    rw [hg_neg1, hg_pos1]
    rcases h_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨t, _, ht⟩ : ∃ t ∈ Icc (-1 : ℝ) 1, g t = 0 := by
    rcases h0_mem with h0 | h0
    · exact intermediate_value_Icc (by norm_num) hg_cont.continuousOn h0
    · exact intermediate_value_Icc' (by norm_num) hg_cont.continuousOn h0
  refine ⟨X ∪ (Y ∩ Iic t), hX_meas.union (hY_meas.inter measurableSet_Iic),
    subset_union_left, union_subset subset_union_left (inter_subset_left.trans subset_union_right), ht⟩

theorem solution (E : Env) (hE : E.Standing) (ls : ℝ) (hls : ls ∈ E.Λ)
    (h : ∃ ω, E.SolvesP2 ls ω) :
    ∃ ω, E.SolvesP2 ls ω ∧ ∀ θ ∈ stateSpace, ω θ = 0 ∨ ω θ = 1 := by
  classical
  have : IsProbabilityMeasure E.G := hE.G_prob
  have : NullSingletonClass E.G := noAtoms_of_absCont_volume hE.G_density
  obtain ⟨ω₀, hω₀⟩ := h
  obtain ⟨⟨hω₀_meas, hω₀_range⟩, hω₀_u, hω₀_v⟩ := hω₀.1
  let u : ℝ → ℝ := E.u
  let v : ℝ → ℝ := fun θ => E.v θ ls
  have hu_meas : Measurable u := hE.u_meas
  have hv_meas : Measurable v := hE.v_meas.comp (measurable_id.prodMk measurable_const)
  have hu_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |u θ| ≤ C := hE.u_bdd
  have hv_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |v θ| ≤ C := by
    obtain ⟨C, hC⟩ := hE.v_bdd
    exact ⟨C, fun θ hθ => hC θ hθ ls hls⟩
  have hu_int : IntegrableOn u stateSpace E.G := integrableOn_stateSpace_of_bounded hu_meas hu_bdd
  have hv_int : IntegrableOn v stateSpace E.G := integrableOn_stateSpace_of_bounded hv_meas hv_bdd
  -- Helper: from a measurable A ⊆ stateSpace with 0 ≤ ∫_A v and ∫_{stateSpace} u * ω₀ ≤ ∫_A u, build solution
  have finish_from_set : ∀ A : Set ℝ, MeasurableSet A → A ⊆ stateSpace →
      0 ≤ ∫ θ in A, v θ ∂E.G →
      ∫ θ in stateSpace, u θ * ω₀ θ ∂E.G ≤ ∫ θ in A, u θ ∂E.G →
      ∃ ω, E.SolvesP2 ls ω ∧ ∀ θ ∈ stateSpace, ω θ = 0 ∨ ω θ = 1 := by
    intro A hA_meas hA_sub hAv hAu
    let ω : ℝ → ℝ := A.indicator (fun _ => 1)
    have hω_meas : Measurable ω := measurable_const.indicator hA_meas
    have hω_range : ∀ θ, ω θ ∈ Icc (0 : ℝ) 1 := by
      intro θ
      by_cases hθ : θ ∈ A <;> simp [ω, hθ]
    have hω_bb : ∀ θ ∈ stateSpace, ω θ = 0 ∨ ω θ = 1 := by
      intro θ _
      by_cases hθ : θ ∈ A <;> simp [ω, hθ]
    have h_int_uω : ∫ θ in stateSpace, u θ * ω θ ∂E.G = ∫ θ in A, u θ ∂E.G := by
      have h_eq : (fun θ => u θ * ω θ) = A.indicator u := by
        ext θ
        by_cases hθ : θ ∈ A <;> simp [ω, hθ]
      rw [h_eq, setIntegral_indicator hA_meas, inter_eq_self_of_subset_right hA_sub]
    have h_int_vω : ∫ θ in stateSpace, v θ * ω θ ∂E.G = ∫ θ in A, v θ ∂E.G := by
      have h_eq : (fun θ => v θ * ω θ) = A.indicator v := by
        ext θ
        by_cases hθ : θ ∈ A <;> simp [ω, hθ]
      rw [h_eq, setIntegral_indicator hA_meas, inter_eq_self_of_subset_right hA_sub]
    have hω_int_u : IntegrableOn (fun θ => u θ * ω θ) stateSpace E.G := by
      obtain ⟨C, hC⟩ := hu_bdd
      refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω_meas) ⟨max C 0, fun θ hθ => ?_⟩
      rw [abs_mul]
      have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
      have h2 : |ω θ| ≤ 1 := by
        rw [abs_of_nonneg (hω_range θ).1]
        exact (hω_range θ).2
      calc |u θ| * |ω θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    have hω₀_int_u : IntegrableOn (fun θ => u θ * ω₀ θ) stateSpace E.G := by
      obtain ⟨C, hC⟩ := hu_bdd
      refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
      rw [abs_mul]
      have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
      have h2 : |ω₀ θ| ≤ 1 := by
        rw [abs_of_nonneg (hω₀_range θ).1]
        exact (hω₀_range θ).2
      calc |u θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    have hω_feas : E.P2Feasible ls ω := by
      refine ⟨⟨hω_meas, hω_range⟩, ?_, ?_⟩
      · have h1 : ∫ θ in stateSpace, u θ * (1 - ω θ) ∂E.G =
            ∫ θ in stateSpace, u θ ∂E.G - ∫ θ in stateSpace, u θ * ω θ ∂E.G := by
          have : (fun θ => u θ * (1 - ω θ)) = fun θ => u θ - u θ * ω θ := by ext θ; ring
          rw [this, integral_sub hu_int hω_int_u]
        have h2 : ∫ θ in stateSpace, u θ * (1 - ω₀ θ) ∂E.G =
            ∫ θ in stateSpace, u θ ∂E.G - ∫ θ in stateSpace, u θ * ω₀ θ ∂E.G := by
          have : (fun θ => u θ * (1 - ω₀ θ)) = fun θ => u θ - u θ * ω₀ θ := by ext θ; ring
          rw [this, integral_sub hu_int hω₀_int_u]
        linarith
      · rw [h_int_vω]
        exact hAv
    have h_obj_ge : E.P2Obj ls ω₀ ≤ E.P2Obj ls ω := by
      dsimp only [Env.P2Obj]
      rw [h_int_uω]
      exact mul_le_mul_of_nonneg_right hAu ENNReal.toReal_nonneg
    refine ⟨ω, ⟨hω_feas, fun ω' hω' => (hω₀.2 ω' hω').trans h_obj_ge⟩, hω_bb⟩
  -- Now construct A!
  let S : ℝ → Set ℝ := fun η => {θ ∈ stateSpace | 0 ≤ u θ + η * v θ}
  let S_strict : ℝ → Set ℝ := fun η => {θ ∈ stateSpace | 0 < u θ + η * v θ}
  have hS_meas : ∀ η, MeasurableSet (S η) := fun η =>
    measurableSet_Icc.inter (measurableSet_le measurable_const (hu_meas.add (measurable_const.mul hv_meas)))
  have hSs_meas : ∀ η, MeasurableSet (S_strict η) := fun η =>
    measurableSet_Icc.inter (measurableSet_lt measurable_const (hu_meas.add (measurable_const.mul hv_meas)))
  let f : ℝ → ℝ := fun η => ∫ θ in S η, v θ ∂E.G
  by_cases hf0 : 0 ≤ f 0
  · refine finish_from_set (S 0) (hS_meas 0) inter_subset_left hf0 ?_
    have h_pw : ∀ θ ∈ stateSpace, u θ * ω₀ θ ≤ (S 0).indicator u θ := by
      intro θ hθ
      by_cases hθS : θ ∈ S 0
      · rw [indicator_of_mem hθS]
        have hu_nn : 0 ≤ u θ := by simpa [S, hθ] using hθS
        exact mul_le_of_le_one_right hu_nn (hω₀_range θ).2
      · rw [indicator_of_notMem hθS]
        have hu_neg : u θ < 0 := by
          by_contra h
          push_neg at h
          exact hθS ⟨hθ, by linarith⟩
        exact mul_nonpos_of_nonpos_of_nonneg hu_neg.le (hω₀_range θ).1
    have h_int_S0 : ∫ θ in S 0, u θ ∂E.G = ∫ θ in stateSpace, (S 0).indicator u θ ∂E.G := by
      rw [setIntegral_indicator (hS_meas 0), inter_eq_self_of_subset_right (fun _ h => h.1)]
    rw [h_int_S0]
    refine setIntegral_mono_on ?_ (hu_int.indicator (hS_meas 0)) measurableSet_Icc h_pw
    obtain ⟨C, hC⟩ := hu_bdd
    refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
    rw [abs_mul]
    have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
    have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
    calc |u θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
      _ = max C 0 := mul_one _
  · push_neg at hf0
    let P : Set ℝ := {θ ∈ stateSpace | 0 < v θ}
    have hP_meas : MeasurableSet P := measurableSet_Icc.inter (measurableSet_lt measurable_const hv_meas)
    by_cases hGP : E.G P = 0
    · let A : Set ℝ := {θ ∈ stateSpace | v θ = 0 ∧ 0 ≤ u θ}
      have hA_meas : MeasurableSet A :=
        measurableSet_Icc.inter ((measurableSet_eq_fun hv_meas measurable_const).inter
          (measurableSet_le measurable_const hu_meas))
      have hAv : 0 ≤ ∫ θ in A, v θ ∂E.G := by
        have : ∫ θ in A, v θ ∂E.G = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => hθ.2.1
        linarith
      have hA_sub : A ⊆ stateSpace := fun _ h => h.1
      refine finish_from_set A hA_meas hA_sub hAv ?_
      have hvω_int : IntegrableOn (fun θ => v θ * ω₀ θ) stateSpace E.G := by
        obtain ⟨C, hC⟩ := hv_bdd
        refine integrableOn_stateSpace_of_bounded (hv_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
        rw [abs_mul]
        have h1 : |v θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
        have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
        calc |v θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      have hss_meas : MeasurableSet stateSpace := measurableSet_Icc
      have hv_ae : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ ≤ 0 := by
        rw [ae_restrict_iff' hss_meas]
        have h_set : {θ | ¬ (θ ∈ stateSpace → v θ ≤ 0)} = P := by
          ext θ; simp [P, Classical.not_imp, not_le]
        rw [ae_iff, h_set]
        exact hGP
      have hvω_nonpos : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ * ω₀ θ ≤ 0 := by
        filter_upwards [hv_ae] with θ hθ
        exact mul_nonpos_of_nonpos_of_nonneg hθ (hω₀_range θ).1
      have hvω_le0 : ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G ≤ 0 :=
        integral_nonpos_of_ae hvω_nonpos
      have hvω_eq0 : ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G = 0 := le_antisymm hvω_le0 hω₀_v
      have hvω_ae0 : ∀ᵐ θ ∂(E.G.restrict stateSpace), v θ * ω₀ θ = 0 := by
        have h_nn : ∀ᵐ θ ∂(E.G.restrict stateSpace), 0 ≤ -(v θ * ω₀ θ) := by
          filter_upwards [hvω_nonpos] with θ hθ; linarith
        have h_int_nn : ∫ θ in stateSpace, -(v θ * ω₀ θ) ∂E.G = 0 := by
          rw [integral_neg, hvω_eq0, neg_zero]
        have h_ae := (integral_eq_zero_iff_of_nonneg_ae h_nn hvω_int.neg).mp h_int_nn
        filter_upwards [h_ae] with θ hθ
        exact neg_eq_zero.mp hθ
      have h_ae_le : ∀ᵐ θ ∂(E.G.restrict stateSpace), u θ * ω₀ θ ≤ A.indicator u θ := by
        filter_upwards [ae_restrict_mem hss_meas, hvω_ae0] with θ hθ hθ0
        rcases mul_eq_zero.mp hθ0 with hv0 | hω0
        · by_cases hu0 : 0 ≤ u θ
          · have hθA : θ ∈ A := ⟨hθ, hv0, hu0⟩
            rw [indicator_of_mem hθA]
            exact mul_le_of_le_one_right hu0 (hω₀_range θ).2
          · push_neg at hu0
            have hθA : θ ∉ A := fun h => hu0.not_ge h.2.2
            rw [indicator_of_notMem hθA]
            exact mul_nonpos_of_nonpos_of_nonneg hu0.le (hω₀_range θ).1
        · rw [hω0, mul_zero]
          by_cases hθA : θ ∈ A
          · rw [indicator_of_mem hθA]; exact hθA.2.2
          · rw [indicator_of_notMem hθA]
      have h_int_A : ∫ θ in A, u θ ∂E.G = ∫ θ in stateSpace, A.indicator u θ ∂E.G := by
        rw [setIntegral_indicator hA_meas, inter_eq_self_of_subset_right hA_sub]
      rw [h_int_A]
      refine integral_mono_ae ?_ (hu_int.indicator hA_meas) h_ae_le
      obtain ⟨C, hC⟩ := hu_bdd
      refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
      rw [abs_mul]
      have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
      have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
      calc |u θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    · -- Case 2b: E.G P > 0
      have hP_sub : P ⊆ stateSpace := fun _ h => h.1
      have hGP_pos : 0 < E.G P := pos_iff_ne_zero.mpr hGP
      have hPv_pos : 0 < ∫ θ in P, v θ ∂E.G := by
        have h_nonneg : ∀ᵐ θ ∂(E.G.restrict P), 0 ≤ v θ := by
          filter_upwards [ae_restrict_mem hP_meas] with θ hθ; exact hθ.2.le
        have h_intP : IntegrableOn v P E.G := hv_int.mono_set hP_sub
        have h_nn : 0 ≤ ∫ θ in P, v θ ∂E.G := setIntegral_nonneg hP_meas fun θ hθ => hθ.2.le
        rcases eq_or_lt_of_le h_nn with h0 | hpos
        · exfalso
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_intP).mp h0.symm
          have hne0 : MeasurableSet {θ | v θ ≠ 0} := (measurableSet_eq_fun hv_meas measurable_const).compl
          have : E.G.restrict P {θ | v θ ≠ 0} = 0 := ae_iff.mp hae0
          rw [Measure.restrict_apply hne0] at this
          have h_sub : P ⊆ {θ | v θ ≠ 0} ∩ P := fun θ hθ => ⟨ne_of_gt hθ.2, hθ⟩
          exact hGP (measure_mono_null h_sub this)
        · exact hpos
      -- Monotonicity of f
      have hf_mono : Monotone f := by
        intro η₁ η₂ hη
        have h_pw : ∀ θ ∈ stateSpace, (S η₁).indicator v θ ≤ (S η₂).indicator v θ := by
          intro θ hθ
          by_cases h1 : θ ∈ S η₁ <;> by_cases h2 : θ ∈ S η₂
          · simp [h1, h2]
          · rw [indicator_of_mem h1, indicator_of_notMem h2]
            have h_1 : 0 ≤ u θ + η₁ * v θ := h1.2
            have h_2 : u θ + η₂ * v θ < 0 := by
              by_contra h; push_neg at h; exact h2 ⟨hθ, h⟩
            have : (η₂ - η₁) * v θ < 0 := by linarith
            have h_lt : η₁ < η₂ := lt_of_le_of_ne hη (fun heq => by subst heq; exact h2 h1)
            nlinarith
          · rw [indicator_of_notMem h1, indicator_of_mem h2]
            have h_1 : u θ + η₁ * v θ < 0 := by
              by_contra h; push_neg at h; exact h1 ⟨hθ, h⟩
            have h_2 : 0 ≤ u θ + η₂ * v θ := h2.2
            have : 0 < (η₂ - η₁) * v θ := by linarith
            have h_lt : η₁ < η₂ := lt_of_le_of_ne hη (fun heq => by subst heq; exact h1 h2)
            nlinarith
          · simp [h1, h2]
        have h_eq1 : f η₁ = ∫ θ in stateSpace, (S η₁).indicator v θ ∂E.G := by
          rw [setIntegral_indicator (hS_meas η₁), inter_eq_self_of_subset_right (fun _ h => h.1)]
        have h_eq2 : f η₂ = ∫ θ in stateSpace, (S η₂).indicator v θ ∂E.G := by
          rw [setIntegral_indicator (hS_meas η₂), inter_eq_self_of_subset_right (fun _ h => h.1)]
        rw [h_eq1, h_eq2]
        exact setIntegral_mono_on (hv_int.indicator (hS_meas η₁)) (hv_int.indicator (hS_meas η₂))
          measurableSet_Icc h_pw
      -- Dominated convergence for large N
      have h_lim_inf : Filter.Tendsto (fun n : ℕ => f (n : ℝ)) Filter.atTop (nhds (∫ θ in P, v θ ∂E.G)) := by
        have h_eq_fn : (fun n : ℕ => f (n : ℝ)) = fun n : ℕ => ∫ θ in stateSpace, (S (n : ℝ)).indicator v θ ∂E.G := by
          ext n
          rw [setIntegral_indicator (hS_meas (n : ℝ)), inter_eq_self_of_subset_right (fun _ h => h.1)]
        have h_eq_P : ∫ θ in P, v θ ∂E.G = ∫ θ in stateSpace, P.indicator v θ ∂E.G := by
          rw [setIntegral_indicator hP_meas, inter_eq_self_of_subset_right hP_sub]
        rw [h_eq_fn, h_eq_P]
        refine tendsto_integral_of_dominated_convergence (fun θ => |v θ|)
          (fun n => (hv_meas.indicator (hS_meas (n : ℝ))).aestronglyMeasurable)
          hv_int.abs (fun n => ?_) ?_
        · filter_upwards with θ
          rw [Real.norm_eq_abs]
          by_cases hθ : θ ∈ S (n : ℝ) <;> simp [hθ, abs_nonneg]
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
          rcases lt_trichotomy (v θ) 0 with hv_neg | hv_zero | hv_pos
          · have hθP : θ ∉ P := fun h => hv_neg.not_gt h.2
            rw [indicator_of_notMem hθP]
            obtain ⟨C, hC⟩ := hu_bdd
            have hCθ : u θ ≤ C := le_trans (le_abs_self _) (hC θ hθ)
            obtain ⟨N, hN⟩ := exists_nat_gt (C / (-v θ))
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
            have hn_gt : C / (-v θ) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
            have h_neg : u θ + (n : ℝ) * v θ < 0 := by
              have : C < (n : ℝ) * (-v θ) := (div_lt_iff₀ (neg_pos.mpr hv_neg)).mp hn_gt
              linarith
            rw [indicator_of_notMem]; exact fun (h : θ ∈ S (n : ℝ)) => h_neg.not_ge h.2
          · simp only [hv_zero, indicator_apply, ite_self, tendsto_const_nhds]
          · have hθP : θ ∈ P := ⟨hθ, hv_pos⟩
            rw [indicator_of_mem hθP]
            obtain ⟨C, hC⟩ := hu_bdd
            have hCθ : -C ≤ u θ := by linarith [neg_abs_le (u θ), hC θ hθ]
            obtain ⟨N, hN⟩ := exists_nat_gt (C / v θ)
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
            have hn_gt : C / v θ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
            have h_pos : 0 ≤ u θ + (n : ℝ) * v θ := by
              have : C < (n : ℝ) * v θ := (div_lt_iff₀ hv_pos).mp hn_gt
              linarith
            rw [indicator_of_mem]; exact ⟨hθ, h_pos⟩
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_lim_inf) _ (half_pos hPv_pos)
      have hN_nonneg : 0 ≤ f (N : ℝ) := by
        have := abs_sub_lt_iff.mp (hN N le_rfl)
        linarith
      let T : Set ℝ := {η : ℝ | 0 ≤ η ∧ 0 ≤ f η}
      have hT_ne : T.Nonempty := ⟨(N : ℝ), Nat.cast_nonneg N, hN_nonneg⟩
      have hT_bdd : BddBelow T := ⟨0, fun _ h => h.1⟩
      let ηs : ℝ := sInf T
      have hηs_nn : 0 ≤ ηs := le_csInf hT_ne fun _ h => h.1
      let E0 : Set ℝ := {θ ∈ stateSpace | u θ + ηs * v θ = 0}
      let B : Set ℝ := E0 ∩ {θ | 0 ≤ v θ}
      let Cset : Set ℝ := E0 ∩ {θ | v θ < 0}
      let A_plus : Set ℝ := S_strict ηs ∪ B
      have hE0_meas : MeasurableSet E0 :=
        measurableSet_Icc.inter (measurableSet_eq_fun (hu_meas.add (measurable_const.mul hv_meas)) measurable_const)
      have hB_meas : MeasurableSet B := hE0_meas.inter (measurableSet_le measurable_const hv_meas)
      have hC_meas : MeasurableSet Cset := hE0_meas.inter (measurableSet_lt hv_meas measurable_const)
      have hAp_meas : MeasurableSet A_plus := (hSs_meas ηs).union hB_meas
      have hAp_sub : A_plus ⊆ stateSpace := union_subset (fun _ h => h.1) (fun _ h => h.1.1)
      -- Show 0 ≤ ∫_{A_plus} v
      have hAp_v : 0 ≤ ∫ θ in A_plus, v θ ∂E.G := by
        have h_lim_plus : Filter.Tendsto (fun n : ℕ => f (ηs + 1 / (n + 1 : ℝ))) Filter.atTop
            (nhds (∫ θ in A_plus, v θ ∂E.G)) := by
          have h_eq_fn : (fun n : ℕ => f (ηs + 1 / (n + 1 : ℝ))) =
              fun n : ℕ => ∫ θ in stateSpace, (S (ηs + 1 / (n + 1 : ℝ))).indicator v θ ∂E.G := by
            ext n
            rw [setIntegral_indicator (hS_meas _), inter_eq_self_of_subset_right (fun _ h => h.1)]
          have h_eq_Ap : ∫ θ in A_plus, v θ ∂E.G = ∫ θ in stateSpace, A_plus.indicator v θ ∂E.G := by
            rw [setIntegral_indicator hAp_meas, inter_eq_self_of_subset_right hAp_sub]
          rw [h_eq_fn, h_eq_Ap]
          refine tendsto_integral_of_dominated_convergence (fun θ => |v θ|)
            (fun n => (hv_meas.indicator (hS_meas (ηs + 1 / (n + 1 : ℝ)))).aestronglyMeasurable)
            hv_int.abs (fun n => ?_) ?_
          · filter_upwards with θ
            rw [Real.norm_eq_abs]
            by_cases hθ : θ ∈ S (ηs + 1 / (n + 1 : ℝ))
            · rw [indicator_of_mem hθ]
            · rw [indicator_of_notMem hθ, abs_zero]; exact abs_nonneg _
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
            rcases lt_trichotomy (u θ + ηs * v θ) 0 with hlt | heq | hgt
            · have hθAp : θ ∉ A_plus := by
                rintro (h1 | h2)
                · exact hlt.not_gt h1.2
                · exact hlt.ne h2.1.2
              rw [indicator_of_notMem hθAp]
              rcases le_or_gt (v θ) 0 with hv_le | hv_pos
              · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ < 0 := by
                  have h1 : 1 / (n + 1 : ℝ) * v θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv_le
                  linarith
                rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
              · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos (neg_pos.mpr hlt) hv_pos)
                refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
                have h_div : 1 / (n + 1 : ℝ) < -(u θ + ηs * v θ) / v θ := by
                  have : 1 / (n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by gcongr
                  exact lt_of_le_of_lt this hM
                have : u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ < 0 := by
                  have : 1 / (n + 1 : ℝ) * v θ < -(u θ + ηs * v θ) := (lt_div_iff₀ hv_pos).mp h_div
                  linarith
                rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
            · by_cases hv_nn : 0 ≤ v θ
              · have hθAp : θ ∈ A_plus := Or.inr ⟨⟨hθ, heq⟩, hv_nn⟩
                rw [indicator_of_mem hθAp]
                refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : 0 ≤ u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ := by
                  have : 0 ≤ 1 / (n + 1 : ℝ) * v θ := mul_nonneg (by positivity) hv_nn
                  linarith
                rw [indicator_of_mem]; exact ⟨hθ, this⟩
              · push_neg at hv_nn
                have hθAp : θ ∉ A_plus := by
                  rintro (h1 | h2)
                  · exact h1.2.ne' heq
                  · exact hv_nn.not_ge h2.2
                rw [indicator_of_notMem hθAp]
                refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ < 0 := by
                  have : 1 / (n + 1 : ℝ) * v θ < 0 := mul_neg_of_pos_of_neg (by positivity) hv_nn
                  linarith
                rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
            · have hθAp : θ ∈ A_plus := Or.inl ⟨hθ, hgt⟩
              rw [indicator_of_mem hθAp]
              rcases le_or_gt 0 (v θ) with hv_nn | hv_neg
              · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                have : 0 ≤ u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ := by
                  have : 0 ≤ 1 / (n + 1 : ℝ) * v θ := mul_nonneg (by positivity) hv_nn
                  linarith
                rw [indicator_of_mem]; exact ⟨hθ, this⟩
              · obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hgt (neg_pos.mpr hv_neg))
                refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
                have h_div : 1 / (n + 1 : ℝ) < (u θ + ηs * v θ) / (-v θ) := by
                  have : 1 / (n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by gcongr
                  exact lt_of_le_of_lt this hM
                have : 0 ≤ u θ + (ηs + 1 / (n + 1 : ℝ)) * v θ := by
                  have : 1 / (n + 1 : ℝ) * (-v θ) < u θ + ηs * v θ := (lt_div_iff₀ (neg_pos.mpr hv_neg)).mp h_div
                  linarith
                rw [indicator_of_mem]; exact ⟨hθ, this⟩
        have h_ev : ∀ n : ℕ, 0 ≤ f (ηs + 1 / (n + 1 : ℝ)) := by
          intro n
          have h_lt : ηs < ηs + 1 / (n + 1 : ℝ) := by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
          obtain ⟨η, hηT, hη_lt⟩ := exists_lt_of_csInf_lt hT_ne h_lt
          exact hηT.2.trans (hf_mono hη_lt.le)
        exact ge_of_tendsto h_lim_plus (Filter.Eventually.of_forall h_ev)
      -- Now find A with S_strict ηs ⊆ A ⊆ S_strict ηs ∪ E0 and ∫_A v = 0
      have h_exists_A : ∃ A : Set ℝ, MeasurableSet A ∧ S_strict ηs ⊆ A ∧ A ⊆ S_strict ηs ∪ E0 ∧
          ∫ θ in A, v θ ∂E.G = 0 := by
        rcases eq_or_lt_of_le hηs_nn with hηs_0 | hηs_pos
        · -- ηs = 0: A_plus ∪ Cset = S 0 has f 0 < 0, while 0 ≤ ∫_{A_plus} v
          have h_union : A_plus ∪ Cset = S 0 := by
            ext θ
            simp only [A_plus, S_strict, B, Cset, E0, S, ← hηs_0, zero_mul, add_zero, mem_union,
              mem_inter_iff, mem_setOf_eq]
            constructor
            · rintro ((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩)
              · exact ⟨h1, h2.le⟩
              · exact ⟨h1, h2.ge⟩
              · exact ⟨h1, h2.ge⟩
            · rintro ⟨h1, h2⟩
              rcases lt_or_eq_of_le h2 with hgt | heq
              · exact Or.inl (Or.inl ⟨h1, hgt⟩)
              · rcases le_or_gt 0 (v θ) with hv_nn | hv_neg
                · exact Or.inl (Or.inr ⟨⟨h1, heq.symm⟩, hv_nn⟩)
                · exact Or.inr ⟨⟨h1, heq.symm⟩, hv_neg⟩
          have h_disj : Disjoint A_plus Cset := by
            rw [disjoint_left]
            rintro θ (h1 | h2) h3
            · exact h1.2.ne' h3.1.2
            · linarith [show (0 : ℝ) ≤ v θ from h2.2, show v θ < 0 from h3.2]
          have h_neg : ∫ θ in A_plus ∪ Cset, v θ ∂E.G ≤ 0 := by
            rw [h_union]; exact hf0.le
          obtain ⟨A, hA_meas, hA1, hA2, hAv⟩ := exists_subset_integral_eq_zero hv_meas hv_bdd
            hAp_meas hC_meas hAp_sub (fun _ h => h.1.1) h_disj (Or.inr ⟨h_neg, hAp_v⟩)
          refine ⟨A, hA_meas, subset_union_left.trans hA1, hA2.trans ?_, hAv⟩
          rintro θ ((h1 | h2) | h3)
          · exact Or.inl h1
          · exact Or.inr h2.1
          · exact Or.inr h3.1
        · -- ηs > 0: A_minus := S_strict ηs ∪ Cset has ∫_{A_minus} v ≤ 0
          let A_minus : Set ℝ := S_strict ηs ∪ Cset
          have hAm_meas : MeasurableSet A_minus := (hSs_meas ηs).union hC_meas
          have hAm_sub : A_minus ⊆ stateSpace := union_subset (fun _ h => h.1) (fun _ h => h.1.1)
          have hAm_v : ∫ θ in A_minus, v θ ∂E.G ≤ 0 := by
            obtain ⟨M, hM⟩ := exists_nat_one_div_lt hηs_pos
            have h_lim_minus : Filter.Tendsto (fun n : ℕ => f (ηs - 1 / (n + M + 1 : ℝ))) Filter.atTop
                (nhds (∫ θ in A_minus, v θ ∂E.G)) := by
              have h_eq_fn : (fun n : ℕ => f (ηs - 1 / (n + M + 1 : ℝ))) =
                  fun n : ℕ => ∫ θ in stateSpace, (S (ηs - 1 / (n + M + 1 : ℝ))).indicator v θ ∂E.G := by
                ext n
                rw [setIntegral_indicator (hS_meas _), inter_eq_self_of_subset_right (fun _ h => h.1)]
              have h_eq_Am : ∫ θ in A_minus, v θ ∂E.G = ∫ θ in stateSpace, A_minus.indicator v θ ∂E.G := by
                rw [setIntegral_indicator hAm_meas, inter_eq_self_of_subset_right hAm_sub]
              rw [h_eq_fn, h_eq_Am]
              refine tendsto_integral_of_dominated_convergence (fun θ => |v θ|)
                (fun n => (hv_meas.indicator (hS_meas (ηs - 1 / (n + M + 1 : ℝ)))).aestronglyMeasurable)
                hv_int.abs (fun n => ?_) ?_
              · filter_upwards with θ
                rw [Real.norm_eq_abs]
                by_cases hθ : θ ∈ S (ηs - 1 / (n + M + 1 : ℝ))
                · rw [indicator_of_mem hθ]
                · rw [indicator_of_notMem hθ, abs_zero]; exact abs_nonneg _
              · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
                rcases lt_trichotomy (u θ + ηs * v θ) 0 with hlt | heq | hgt
                · have hθAm : θ ∉ A_minus := by
                    rintro (h1 | h2)
                    · exact hlt.not_gt h1.2
                    · exact hlt.ne h2.1.2
                  rw [indicator_of_notMem hθAm]
                  rcases le_or_gt 0 (v θ) with hv_nn | hv_neg
                  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                    have : u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ < 0 := by
                      have : 0 ≤ 1 / (n + M + 1 : ℝ) * v θ := mul_nonneg (by positivity) hv_nn
                      linarith
                    rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
                  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos (neg_pos.mpr hlt) (neg_pos.mpr hv_neg))
                    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn => ?_
                    have h_div : 1 / (n + M + 1 : ℝ) < -(u θ + ηs * v θ) / (-v θ) := by
                      have : 1 / (n + M + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by
                        gcongr; norm_cast; omega
                      exact lt_of_le_of_lt this hK
                    have : u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ < 0 := by
                      have : 1 / (n + M + 1 : ℝ) * (-v θ) < -(u θ + ηs * v θ) := (lt_div_iff₀ (neg_pos.mpr hv_neg)).mp h_div
                      linarith
                    rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
                · rcases lt_or_ge (v θ) 0 with hv_neg | hv_nn
                  · have hθAm : θ ∈ A_minus := Or.inr ⟨⟨hθ, heq⟩, hv_neg⟩
                    rw [indicator_of_mem hθAm]
                    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                    have : 0 ≤ u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ := by
                      have : 1 / (n + M + 1 : ℝ) * v θ < 0 := mul_neg_of_pos_of_neg (by positivity) hv_neg
                      linarith
                    rw [indicator_of_mem]; exact ⟨hθ, this⟩
                  · rcases eq_or_lt_of_le hv_nn with hv_zero | hv_pos
                    · simp only [hv_zero, indicator_apply, ite_self, tendsto_const_nhds]
                    · have hθAm : θ ∉ A_minus := by
                        rintro (h1 | h2)
                        · exact h1.2.ne' heq
                        · exact hv_pos.not_gt h2.2
                      rw [indicator_of_notMem hθAm]
                      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                      have : u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ < 0 := by
                        have : 0 < 1 / (n + M + 1 : ℝ) * v θ := mul_pos (by positivity) hv_pos
                        linarith
                      rw [indicator_of_notMem]; exact fun (h : θ ∈ S _) => this.not_ge h.2
                · have hθAm : θ ∈ A_minus := Or.inl ⟨hθ, hgt⟩
                  rw [indicator_of_mem hθAm]
                  rcases le_or_gt (v θ) 0 with hv_le | hv_pos
                  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
                    have : 0 ≤ u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ := by
                      have : 1 / (n + M + 1 : ℝ) * v θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv_le
                      linarith
                    rw [indicator_of_mem]; exact ⟨hθ, this⟩
                  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hgt hv_pos)
                    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn => ?_
                    have h_div : 1 / (n + M + 1 : ℝ) < (u θ + ηs * v θ) / v θ := by
                      have : 1 / (n + M + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by
                        gcongr; norm_cast; omega
                      exact lt_of_le_of_lt this hK
                    have : 0 ≤ u θ + (ηs - 1 / (n + M + 1 : ℝ)) * v θ := by
                      have : 1 / (n + M + 1 : ℝ) * v θ < u θ + ηs * v θ := (lt_div_iff₀ hv_pos).mp h_div
                      linarith
                    rw [indicator_of_mem]; exact ⟨hθ, this⟩
            have h_ev : ∀ n : ℕ, f (ηs - 1 / (n + M + 1 : ℝ)) ≤ 0 := by
              intro n
              have h_le : 1 / (n + M + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by
                gcongr; norm_cast; omega
              have h_nn : 0 ≤ ηs - 1 / (n + M + 1 : ℝ) := by linarith
              have h_lt : ηs - 1 / (n + M + 1 : ℝ) < ηs := by linarith [show (0 : ℝ) < 1 / (n + M + 1 : ℝ) by positivity]
              by_contra h_pos
              push_neg at h_pos
              have h_mem : ηs - 1 / (n + M + 1 : ℝ) ∈ T := ⟨h_nn, h_pos.le⟩
              exact h_lt.not_ge (csInf_le hT_bdd h_mem)
            exact le_of_tendsto h_lim_minus (Filter.Eventually.of_forall h_ev)
          -- Compare ∫_{S_strict ηs} v with 0
          by_cases hSs_v : 0 ≤ ∫ θ in S_strict ηs, v θ ∂E.G
          · have h_disj : Disjoint (S_strict ηs) Cset := by
              rw [disjoint_left]
              intro θ h1 h2
              exact h1.2.ne' h2.1.2
            obtain ⟨A, hA_meas, hA1, hA2, hAv⟩ := exists_subset_integral_eq_zero hv_meas hv_bdd
              (hSs_meas ηs) hC_meas (fun _ h => h.1) (fun _ h => h.1.1) h_disj
              (Or.inr ⟨hAm_v, hSs_v⟩)
            exact ⟨A, hA_meas, hA1, hA2.trans (union_subset_union_right _ inter_subset_left), hAv⟩
          · push_neg at hSs_v
            have h_disj : Disjoint (S_strict ηs) B := by
              rw [disjoint_left]
              intro θ h1 h2
              exact h1.2.ne' h2.1.2
            obtain ⟨A, hA_meas, hA1, hA2, hAv⟩ := exists_subset_integral_eq_zero hv_meas hv_bdd
              (hSs_meas ηs) hB_meas (fun _ h => h.1) (fun _ h => h.1.1) h_disj
              (Or.inl ⟨hSs_v.le, hAp_v⟩)
            exact ⟨A, hA_meas, hA1, hA2.trans (union_subset_union_right _ inter_subset_left), hAv⟩
      obtain ⟨A, hA_meas, hA_lo, hA_hi, hAv⟩ := h_exists_A
      have hA_sub : A ⊆ stateSpace := hA_hi.trans (union_subset (fun _ h => h.1) (fun _ h => h.1))
      refine finish_from_set A hA_meas hA_sub hAv.ge ?_
      -- Finally prove ∫ u * ω₀ ≤ ∫_A u using (u + ηs * v) * ω₀ ≤ A.indicator (u + ηs * v)
      let w : ℝ → ℝ := fun θ => u θ + ηs * v θ
      have hw_meas : Measurable w := hu_meas.add (measurable_const.mul hv_meas)
      have hw_int : IntegrableOn w stateSpace E.G := hu_int.add (hv_int.const_mul ηs)
      have hw_pw : ∀ θ ∈ stateSpace, w θ * ω₀ θ ≤ A.indicator w θ := by
        intro θ hθ
        rcases lt_trichotomy (w θ) 0 with hlt | heq | hgt
        · have hθA : θ ∉ A := by
            intro h
            rcases hA_hi h with h1 | h2
            · exact hlt.not_gt h1.2
            · exact hlt.ne h2.2
          rw [indicator_of_notMem hθA]
          exact mul_nonpos_of_nonpos_of_nonneg hlt.le (hω₀_range θ).1
        · rw [heq, zero_mul]
          by_cases hθA : θ ∈ A <;> simp [hθA, heq]
        · have hθA : θ ∈ A := hA_lo ⟨hθ, hgt⟩
          rw [indicator_of_mem hθA]
          exact mul_le_of_le_one_right hgt.le (hω₀_range θ).2
      have hω₀_int_u : IntegrableOn (fun θ => u θ * ω₀ θ) stateSpace E.G := by
        obtain ⟨C, hC⟩ := hu_bdd
        refine integrableOn_stateSpace_of_bounded (hu_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
        rw [abs_mul]
        have h1 : |u θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
        have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
        calc |u θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      have hω₀_int_v : IntegrableOn (fun θ => v θ * ω₀ θ) stateSpace E.G := by
        obtain ⟨C, hC⟩ := hv_bdd
        refine integrableOn_stateSpace_of_bounded (hv_meas.mul hω₀_meas) ⟨max C 0, fun θ hθ => ?_⟩
        rw [abs_mul]
        have h1 : |v θ| ≤ max C 0 := (hC θ hθ).trans (le_max_left _ _)
        have h2 : |ω₀ θ| ≤ 1 := by rw [abs_of_nonneg (hω₀_range θ).1]; exact (hω₀_range θ).2
        calc |v θ| * |ω₀ θ| ≤ max C 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      have hwω₀_int : IntegrableOn (fun θ => w θ * ω₀ θ) stateSpace E.G := by
        have : (fun θ => w θ * ω₀ θ) = fun θ => u θ * ω₀ θ + ηs * (v θ * ω₀ θ) := by ext θ; simp [w]; ring
        rw [this]
        exact hω₀_int_u.add (hω₀_int_v.const_mul ηs)
      have h_int_ineq := setIntegral_mono_on hwω₀_int (hw_int.indicator hA_meas) measurableSet_Icc hw_pw
      have h_lhs : ∫ θ in stateSpace, w θ * ω₀ θ ∂E.G =
          ∫ θ in stateSpace, u θ * ω₀ θ ∂E.G + ηs * ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G := by
        have : (fun θ => w θ * ω₀ θ) = fun θ => u θ * ω₀ θ + ηs * (v θ * ω₀ θ) := by ext θ; simp [w]; ring
        rw [this, integral_add hω₀_int_u (hω₀_int_v.const_mul ηs), integral_const_mul]
      have h_rhs : ∫ θ in stateSpace, A.indicator w θ ∂E.G =
          ∫ θ in A, u θ ∂E.G + ηs * ∫ θ in A, v θ ∂E.G := by
        rw [setIntegral_indicator hA_meas, inter_eq_self_of_subset_right hA_sub]
        have : (fun θ => w θ) = fun θ => u θ + ηs * v θ := rfl
        rw [this, integral_add (hu_int.mono_set hA_sub) ((hv_int.mono_set hA_sub).const_mul ηs),
          integral_const_mul]
      rw [h_lhs, h_rhs, hAv, mul_zero, add_zero] at h_int_ineq
      have h_extra : 0 ≤ ηs * ∫ θ in stateSpace, v θ * ω₀ θ ∂E.G := mul_nonneg hηs_nn hω₀_v
      linarith
