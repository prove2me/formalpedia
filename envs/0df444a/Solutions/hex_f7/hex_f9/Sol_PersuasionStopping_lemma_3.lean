-- Prove2me | solution 1 for PersuasionStopping.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:06:55.995498+00:00
-- url     : https://prove2.me/submissions/b118836a-fcca-4095-8ed0-809cc5ebc294

import Mathlib
import Definitions.hex_6a.hex_ba.Def_PersuasionStopping_Strategy

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping

/-! ## Part 0: Càdlàg & simplex properties of `simplePath` (from Lemma 2 Part A) -/

private lemma ae_inSupport {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : Measure X) :
    ∀ᵐ p ∂f, InSupport f p := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  have hsub : {p : X | ¬ InSupport f p} ⊆ ⋃ b ∈ {b ∈ B | f b = 0}, b := by
    intro p hp
    simp only [InSupport, not_forall, not_lt, nonpos_iff_eq_zero] at hp
    rcases hp with ⟨s, hs, hfs⟩
    rcases hB.mem_nhds_iff.mp hs with ⟨b, hbB, hpb, hbs⟩
    exact mem_iUnion₂.2 ⟨b, ⟨hbB, measure_mono_null hbs hfs⟩, hpb⟩
  have hnull : f (⋃ b ∈ {b ∈ B | f b = 0}, b) = 0 := by
    rw [measure_biUnion_null_iff (hBc.mono fun _ h => h.1)]
    intro b hb
    exact hb.2
  rw [ae_iff]
  exact measure_mono_null hsub hnull

private lemma inSupport_mem_D {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {p : (Θ → ℝ) × ℝ}
    (hp : InSupport f p) : p ∈ M.D := by
  by_contra hnot
  have hclosed : IsClosed M.D := (isClosed_stdSimplex ℝ Θ).prod isClosed_Icc
  have hpos : 0 < f M.Dᶜ := hp M.Dᶜ (hclosed.isOpen_compl.mem_nhds hnot)
  rw [hf.2.1] at hpos
  exact lt_irrefl 0 hpos

private lemma contBeliefN_mem_simplex {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {s : ℝ}
    (hpos : 0 < f {q | s < q.2}) : contBeliefN f s ∈ stdSimplex ℝ Θ := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  set S : Set ((Θ → ℝ) × ℝ) := {q | s < q.2}
  have hr_pos : 0 < f.real S := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top f S)
  have hint : ∀ θ, Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) (f.restrict S) := fun θ =>
    Integrable.of_bound ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable 1
      (ae_restrict_of_ae (hfD.mono fun p hp => by
        rw [Real.norm_of_nonneg (hp.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le))
  refine ⟨fun θ => ?_, ?_⟩
  · simp only [contBeliefN, Pi.smul_apply, smul_eq_mul, contBelief]
    refine mul_nonneg (inv_nonneg.2 hr_pos.le) ?_
    exact setIntegral_nonneg_of_ae (hfD.mono fun p hp => hp.1.1 θ)
  · simp only [contBeliefN, Pi.smul_apply, smul_eq_mul, contBelief, ← Finset.mul_sum]
    rw [← integral_finsetSum _ fun θ _ => hint θ]
    have hsum1 : ∫ p in S, (∑ θ, p.1 θ) ∂f = f.real S := by
      have hcongr : ∫ p in S, (∑ θ, p.1 θ) ∂f = ∫ _p in S, (1 : ℝ) ∂f :=
        integral_congr_ae (ae_restrict_of_ae (hfD.mono fun p hp => hp.1.2))
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
    rw [hsum1, inv_mul_cancel₀ hr_pos.ne']

private lemma tendsto_contBeliefN_right {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {t₀ : ℝ}
    (hpos : 0 < f {q | t₀ < q.2}) :
    Tendsto (contBeliefN f) (𝓝[Ici t₀] t₀) (𝓝 (contBeliefN f t₀)) := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hm_tend : Tendsto (fun s => f.real {q : (Θ → ℝ) × ℝ | s < q.2})
      (𝓝[Ici t₀] t₀) (𝓝 (f.real {q : (Θ → ℝ) × ℝ | t₀ < q.2})) := by
    have h_ind_meas : ∀ᶠ s in 𝓝[Ici t₀] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q) f :=
      Eventually.of_forall fun s =>
        aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[Ici t₀] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q‖ ≤ 1 :=
      Eventually.of_forall fun s => Eventually.of_forall fun q => by
        by_cases hq : s < q.2 <;> simp [hq]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q)
        (𝓝[Ici t₀] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ < q.2}).indicator (fun _ => (1 : ℝ)) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ < q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with s hs
        simp [hq, mem_Iio.1 hs]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ s < q.2 := fun h => hq (lt_of_le_of_lt hs h)
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      setIntegral_const, smul_eq_mul, mul_one] at h_int
    exact h_int
  have hb_tend : Tendsto (contBelief f) (𝓝[Ici t₀] t₀) (𝓝 (contBelief f t₀)) := by
    rw [tendsto_pi_nhds]
    intro θ
    have hF_meas : AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => q.1 θ) f :=
      ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
    have h_ind_meas : ∀ᶠ s in 𝓝[Ici t₀] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q) f :=
      Eventually.of_forall fun s => hF_meas.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[Ici t₀] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q‖ ≤ 1 := by
      refine Eventually.of_forall fun s => hfD.mono fun q hq => ?_
      by_cases hs : s < q.2
      · have hmem : q ∈ ({q : (Θ → ℝ) × ℝ | s < q.2} : Set _) := hs
        rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (hq.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hq.1.1 θ') (Finset.mem_univ θ)).trans hq.1.2.le
      · simp [hs]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q)
        (𝓝[Ici t₀] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ < q.2}).indicator (fun q => q.1 θ) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ < q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hq)] with s hs
        simp [hq, mem_Iio.1 hs]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ s < q.2 := fun h => hq (lt_of_le_of_lt hs h)
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd)] at h_int
    exact h_int
  have hr_pos : f.real {q : (Θ → ℝ) × ℝ | t₀ < q.2} ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top f _)).ne'
  exact (hm_tend.inv₀ hr_pos).smul hb_tend

private lemma tendsto_contBeliefN_left {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) {t₀ : ℝ}
    (hpos : 0 < f {q | t₀ ≤ q.2}) :
    Tendsto (contBeliefN f) (𝓝[<] t₀)
      (𝓝 ((f.real {q | t₀ ≤ q.2})⁻¹ • fun θ => ∫ q in {q | t₀ ≤ q.2}, q.1 θ ∂f)) := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hm_tend : Tendsto (fun s => f.real {q : (Θ → ℝ) × ℝ | s < q.2})
      (𝓝[<] t₀) (𝓝 (f.real {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2})) := by
    have h_ind_meas : ∀ᶠ s in 𝓝[<] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q) f :=
      Eventually.of_forall fun s =>
        aestronglyMeasurable_const.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[<] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q‖ ≤ 1 :=
      Eventually.of_forall fun s => Eventually.of_forall fun q => by
        by_cases hq : s < q.2 <;> simp [hq]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun _ => (1 : ℝ)) q)
        (𝓝[<] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ ≤ q.2}).indicator (fun _ => (1 : ℝ)) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ ≤ q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsq : s < q.2 := lt_of_lt_of_le (mem_Iio.1 hs) hq
        simp [hq, hsq]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 hq))] with s hs
        have hns : ¬ s < q.2 := not_lt.2 (mem_Ioi.1 hs).le
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      integral_indicator (measurableSet_le measurable_const measurable_snd),
      setIntegral_const, smul_eq_mul, mul_one] at h_int
    exact h_int
  have hb_tend : Tendsto (contBelief f) (𝓝[<] t₀)
      (𝓝 (fun θ => ∫ q in {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2}, q.1 θ ∂f)) := by
    rw [tendsto_pi_nhds]
    intro θ
    have hF_meas : AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => q.1 θ) f :=
      ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
    have h_ind_meas : ∀ᶠ s in 𝓝[<] t₀,
        AEStronglyMeasurable (fun q : (Θ → ℝ) × ℝ => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q) f :=
      Eventually.of_forall fun s => hF_meas.indicator (measurableSet_lt measurable_const measurable_snd)
    have h_bd : ∀ᶠ s in 𝓝[<] t₀, ∀ᵐ q ∂f,
        ‖({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q‖ ≤ 1 := by
      refine Eventually.of_forall fun s => hfD.mono fun q hq => ?_
      by_cases hs : s < q.2
      · have hmem : q ∈ ({q : (Θ → ℝ) × ℝ | s < q.2} : Set _) := hs
        rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (hq.1.1 θ)]
        exact (Finset.single_le_sum (fun θ' _ => hq.1.1 θ') (Finset.mem_univ θ)).trans hq.1.2.le
      · simp [hs]
    have h_lim : ∀ᵐ q ∂f, Tendsto
        (fun s => ({q : (Θ → ℝ) × ℝ | s < q.2}).indicator (fun q => q.1 θ) q)
        (𝓝[<] t₀)
        (𝓝 (({q : (Θ → ℝ) × ℝ | t₀ ≤ q.2}).indicator (fun q => q.1 θ) q)) := by
      refine Eventually.of_forall fun q => ?_
      by_cases hq : t₀ ≤ q.2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsq : s < q.2 := lt_of_lt_of_le (mem_Iio.1 hs) hq
        simp [hq, hsq]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.1 hq))] with s hs
        have hns : ¬ s < q.2 := not_lt.2 (mem_Ioi.1 hs).le
        simp [hq, hns]
    have h_int := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      h_ind_meas h_bd (integrable_const 1) h_lim
    simp only [integral_indicator (measurableSet_lt measurable_const measurable_snd),
      integral_indicator (measurableSet_le measurable_const measurable_snd)] at h_int
    exact h_int
  have hr_pos : f.real {q : (Θ → ℝ) × ℝ | t₀ ≤ q.2} ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hpos.ne' (measure_ne_top f _)).ne'
  exact (hm_tend.inv₀ hr_pos).smul hb_tend

private lemma simplePath_cadlag_simplex {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) :
    ∀ᵐ ω ∂f, (∀ t ∈ M.T, simpleProc f t ω ∈ stdSimplex ℝ Θ) ∧ IsCadlagOn M.Tbar (fun t => simpleProc f t ω) := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have hfSupp : ∀ᵐ p ∂f, InSupport f p := ae_inSupport f
  have hsup_bdd : BddAbove {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)} := by
    refine ⟨M.Tbar, ?_⟩
    rintro t ⟨μ, hμ⟩
    exact (inSupport_mem_D M hf hμ).2.2
  have hsup_nonempty : {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)}.Nonempty := by
    rcases hfSupp.exists with ⟨p, hp⟩
    exact ⟨p.2, p.1, hp⟩
  have h_pos_of_lt_sup : ∀ s, s < Model.supTime f → 0 < f {q | s < q.2} := by
    intro s hs
    rw [Model.supTime, lt_csSup_iff hsup_bdd hsup_nonempty] at hs
    rcases hs with ⟨t', ⟨μ', hμ'⟩, hst'⟩
    exact hμ' {q | s < q.2} ((isOpen_lt continuous_const continuous_snd).mem_nhds hst')
  have hae_good : ∀ᵐ p ∂f, p ∈ M.D ∧ p.2 ≤ Model.supTime f ∧
      (p.2 = Model.supTime f → 0 < f {q | q.2 = Model.supTime f}) := by
    have hae_sup : ∀ᵐ p ∂f, p.2 ≤ Model.supTime f :=
      hfSupp.mono fun p hp => le_csSup hsup_bdd ⟨p.1, hp⟩
    have hae_top : ∀ᵐ p ∂f, p.2 = Model.supTime f → 0 < f {q | q.2 = Model.supTime f} := by
      by_cases h0 : f {q | q.2 = Model.supTime f} = 0
      · have hne : ∀ᵐ p ∂f, p.2 ≠ Model.supTime f := by
          rw [ae_iff]; convert h0 using 2; ext p; simp
        exact hne.mono fun p hp heq => absurd heq hp
      · exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.2 h0
    exact hfD.and (hae_sup.and hae_top)
  filter_upwards [hae_good] with p ⟨hpD, hp_le, hp_top⟩
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro s _
    change simplePath f p s ∈ stdSimplex ℝ Θ
    by_cases hsp : s < p.2
    · rw [simplePath, if_pos hsp]
      exact contBeliefN_mem_simplex M hf (h_pos_of_lt_sup s (hsp.trans_le hp_le))
    · rw [simplePath, if_neg hsp]
      exact hpD.1
  · intro t _
    change ContinuousWithinAt (simplePath f p) (Ici t) t
    by_cases htp : t < p.2
    · have hpos_t : 0 < f {q | t < q.2} := h_pos_of_lt_sup t (htp.trans_le hp_le)
      have hcont := tendsto_contBeliefN_right M hf hpos_t
      have hev : ∀ᶠ s in 𝓝[Ici t] t, simplePath f p s = contBeliefN f s := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htp)] with s hs
        simp [simplePath, mem_Iio.1 hs]
      rw [ContinuousWithinAt, simplePath, if_pos htp]
      exact hcont.congr' (hev.mono fun _ h => h.symm)
    · have hev : ∀ᶠ s in 𝓝[Ici t] t, simplePath f p s = p.1 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ s < p.2 := not_lt.2 ((not_lt.1 htp).trans hs)
        simp [simplePath, hns]
      rw [ContinuousWithinAt, simplePath, if_neg htp]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · intro t _
    change ∃ l : Θ → ℝ, Tendsto (simplePath f p) (𝓝[<] t) (𝓝 l)
    by_cases hpt : p.2 < t
    · refine ⟨p.1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpt)] with s hs
      simp [simplePath, (mem_Ioi.1 hs).not_gt]
    · have hle : t ≤ p.2 := not_lt.1 hpt
      have hpos_le : 0 < f {q | t ≤ q.2} := by
        by_cases hlt : t < Model.supTime f
        · exact (h_pos_of_lt_sup t hlt).trans_le (measure_mono fun q (h : t < q.2) => show t ≤ q.2 from h.le)
        · have hteq : t = Model.supTime f := le_antisymm (hle.trans hp_le) (not_lt.1 hlt)
          have hpeq : p.2 = Model.supTime f := le_antisymm hp_le (hteq ▸ hle)
          exact (hp_top hpeq).trans_le
            (measure_mono fun q (hq : q.2 = Model.supTime f) => show t ≤ q.2 from (hteq ▸ hq).ge)
      have hcont := tendsto_contBeliefN_left M hf hpos_le
      refine ⟨_, hcont.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [simplePath, (mem_Iio.1 hs).trans_le hle]

/-! ## Part 1: Jensen's inequality on `stdSimplex ℝ Θ` without continuity on boundary -/

private lemma convexOn_stdSimplex_integral_le {Θ α : Type} [Fintype Θ] [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : (Θ → ℝ) → ℝ}
    (hg : ConvexOn ℝ (stdSimplex ℝ Θ) g) {f : α → (Θ → ℝ)}
    (hf_mem : ∀ᵐ a ∂ν, f a ∈ stdSimplex ℝ Θ) (hf_int : Integrable f ν)
    (hg_int : Integrable (fun a => g (f a)) ν) :
    g (∫ a, f a ∂ν) ≤ ∫ a, g (f a) ∂ν := by
  classical
  set x : Θ → ℝ := ∫ a, f a ∂ν
  have hx_mem : x ∈ stdSimplex ℝ Θ :=
    (convex_stdSimplex ℝ Θ).integral_mem (isClosed_stdSimplex ℝ Θ) hf_mem hf_int
  have hex_pos : ∃ θ₀ : Θ, 0 < x θ₀ := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ θ : Θ, x θ = 0 := Finset.sum_eq_zero fun θ _ => le_antisymm (hnone θ) (hx_mem.1 θ)
    linarith [hx_mem.2]
  obtain ⟨θ₀, hθ₀⟩ := hex_pos
  let S₀ : Type := {θ : Θ // 0 < x θ}
  let θ₀' : S₀ := ⟨θ₀, hθ₀⟩
  have hf_zero_off : ∀ θ : Θ, x θ = 0 → ∀ᵐ a ∂ν, f a θ = 0 := by
    intro θ hxθ
    have hcoord_int : Integrable (fun a => f a θ) ν :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integrable_comp hf_int
    have hint0 : ∫ a, f a θ ∂ν = 0 := by
      have hev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integral_comp_comm hf_int
      simpa [x, hxθ] using hev
    rw [integral_eq_zero_iff_of_nonneg_ae (hf_mem.mono fun a ha => ha.1 θ) hcoord_int] at hint0
    exact hint0
  have hf_face : ∀ᵐ a ∂ν, f a ∈ stdSimplex ℝ Θ ∧ ∀ θ, x θ = 0 → f a θ = 0 := by
    have hfin : ∀ᵐ a ∂ν, ∀ θ, x θ = 0 → f a θ = 0 := by
      rw [ae_all_iff]
      intro θ
      by_cases h : x θ = 0
      · exact (hf_zero_off θ h).mono fun _ ha _ => ha
      · exact Eventually.of_forall fun _ h0 => absurd h0 h
    exact hf_mem.and hfin
  let sumMap : (S₀ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ θ : S₀, v θ
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  let K : Submodule ℝ (S₀ → ℝ) := LinearMap.ker sumMap
  let T : K →ₗ[ℝ] (Θ → ℝ) :=
    { toFun := fun v θ => if h : 0 < x θ then v.1 ⟨θ, h⟩ else 0
      map_add' := fun u v => by ext θ; dsimp; split_ifs <;> simp
      map_smul' := fun c v => by ext θ; dsimp; split_ifs <;> simp }
  have hT_sum : ∀ v : K, ∑ θ : Θ, T v θ = 0 := by
    intro v
    have h1 : ∑ θ : Θ, T v θ = ∑ θ ∈ Finset.univ.filter (fun θ : Θ => 0 < x θ), T v θ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ : Θ => 0 < x θ)]
      have h0 : ∑ θ ∈ Finset.univ.filter (fun θ : Θ => ¬ 0 < x θ), T v θ = 0 := by
        refine Finset.sum_eq_zero fun θ hθ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
        simp [T, dif_neg hθ]
      rw [h0, add_zero]
    rw [h1]
    have h2 : ∑ θ ∈ Finset.univ.filter (fun θ : Θ => 0 < x θ), T v θ = ∑ θ : S₀, v.1 θ := by
      refine Finset.sum_bij (fun θ hθ => ⟨θ, (Finset.mem_filter.1 hθ).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun θ _ => ⟨θ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, θ.2⟩, rfl⟩)
        (fun θ hθ => by simp [T, dif_pos (Finset.mem_filter.1 hθ).2])
    rw [h2]
    exact v.2
  let U : Set K := {v : K | ∀ θ : S₀, 0 < x θ.1 + v.1 θ}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ θ : S₀, {v : K | 0 < x θ.1 + v.1 θ} := by ext v; simp [U]
    rw [heq]
    refine isOpen_iInter_of_finite fun θ => ?_
    have hc : Continuous (fun v : K => x θ.1 + v.1 θ) :=
      continuous_const.add ((continuous_apply θ).comp continuous_subtype_val)
    exact isOpen_Ioi.preimage hc
  have hU_conv : Convex ℝ U := by
    intro u hu v hv a b ha hb hab θ
    have hu' := hu θ
    have hv' := hv θ
    have heq : x θ.1 + (a • u + b • v).1 θ = a * (x θ.1 + u.1 θ) + b * (x θ.1 + v.1 θ) := by
      simp only [SetLike.val_smul, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc x θ.1 + (a * u.1 θ + b * v.1 θ)
          = (a + b) * x θ.1 + (a * u.1 θ + b * v.1 θ) := by rw [hab, one_mul]
        _ = a * (x θ.1 + u.1 θ) + b * (x θ.1 + v.1 θ) := by ring
    rw [heq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hv'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu') (mul_nonneg hb hv'.le)
  have hext_mem : ∀ v ∈ U, x + T v ∈ stdSimplex ℝ Θ := by
    intro v hv
    refine ⟨fun θ => ?_, ?_⟩
    · dsimp [T]; split_ifs with h
      · exact (hv ⟨θ, h⟩).le
      · simpa using hx_mem.1 θ
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hx_mem.2, hT_sum v, add_zero]
  let φ : K → ℝ := fun v => g (x + T v)
  have hφ_conv : ConvexOn ℝ U φ := by
    refine ⟨hU_conv, fun u hu v hv a b ha hb hab => ?_⟩
    have heq : x + T (a • u + b • v) = a • (x + T u) + b • (x + T v) := by
      rw [map_add, map_smul, map_smul]
      ext θ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc x θ + (a * T u θ + b * T v θ)
          = (a + b) * x θ + (a * T u θ + b * T v θ) := by rw [hab, one_mul]
        _ = a * (x θ + T u θ) + b * (x θ + T v θ) := by ring
    dsimp [φ]
    rw [heq]
    exact hg.2 (hext_mem u hu) (hext_mem v hv) ha hb hab
  have hφ_cont : ContinuousOn φ U := hφ_conv.continuousOn hU_open
  let Epi : Set (K × ℝ) := {p : K × ℝ | p.1 ∈ U ∧ φ p.1 < p.2}
  have hEpi_conv : Convex ℝ Epi := by
    rintro ⟨u, r₁⟩ ⟨huU, hr₁⟩ ⟨v, r₂⟩ ⟨hvU, hr₂⟩ a b ha hb hab
    refine ⟨hU_conv huU hvU ha hb hab, ?_⟩
    have hcv := hφ_conv.2 huU hvU ha hb hab
    dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at *
    have hle : a * φ u + b * φ v < a * r₁ + b * r₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hr₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr₁ ha_pos) (mul_le_mul_of_nonneg_left hr₂.le hb)
    exact hcv.trans_lt hle
  have hEpi_open : IsOpen Epi := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v₀, r₀⟩ ⟨hv₀, hr₀⟩
    have hcont_v₀ : ContinuousAt φ v₀ := hφ_cont.continuousAt (hU_open.mem_nhds hv₀)
    have hlt : φ v₀ < (φ v₀ + r₀) / 2 := by linarith
    have h_ev₁ : ∀ᶠ v in 𝓝 v₀, v ∈ U ∧ φ v < (φ v₀ + r₀) / 2 :=
      Filter.Eventually.and (hU_open.mem_nhds hv₀) (hcont_v₀.eventually (Iio_mem_nhds hlt))
    have h_ev₂ : ∀ᶠ r in 𝓝 r₀, (φ v₀ + r₀) / 2 < r := Ioi_mem_nhds (by linarith)
    filter_upwards [(continuous_fst.continuousAt.eventually h_ev₁).and
      (continuous_snd.continuousAt.eventually h_ev₂)] with p ⟨⟨hpU, hpφ⟩, hpr⟩
    exact ⟨hpU, hpφ.trans hpr⟩
  have h0U : (0 : K) ∈ U := fun θ => by simpa using θ.2
  have hnot : ((0 : K), φ 0) ∉ Epi := fun h => lt_irrefl _ h.2
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hEpi_conv hEpi_open hnot
  have hL01_neg : L (0, 1) < 0 := by
    have h1 := hL ((0 : K), φ 0 + 1) ⟨h0U, by linarith⟩
    have heq : ((0 : K), φ 0 + 1) = ((0 : K), φ 0) + ((0 : K), 1) := by ext <;> simp
    rw [heq, map_add] at h1
    linarith
  set a : ℝ := - L (0, 1)
  have ha_pos : 0 < a := neg_pos.2 hL01_neg
  have h_sup_U : ∀ v ∈ U, φ 0 + L (v, 0) / a ≤ φ v := by
    intro v hv
    have h_eps : ∀ ε : ℝ, 0 < ε → L (v, 0) < (φ v + ε - φ 0) * a := by
      intro ε hε
      have h1 := hL (v, φ v + ε) ⟨hv, by linarith⟩
      have heq1 : (v, φ v + ε) = (v, 0) + (φ v + ε) • ((0 : K), 1) := by ext <;> simp
      have heq0 : ((0 : K), φ 0) = (φ 0) • ((0 : K), 1) := by ext <;> simp
      rw [heq1, heq0, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      have ha_def : L (0, 1) = -a := by dsimp [a]; ring
      rw [ha_def] at h1
      nlinarith
    have hle : L (v, 0) ≤ (φ v - φ 0) * a := by
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      have h1 := h_eps (δ / a) (div_pos hδ ha_pos)
      have heq : (φ v + δ / a - φ 0) * a = (φ v - φ 0) * a + δ := by
        field_simp [ha_pos.ne']; ring
      rw [heq] at h1
      linarith
    rw [← le_sub_iff_add_le', div_le_iff₀ ha_pos]
    linarith
  let projK : (Θ → ℝ) →L[ℝ] K :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y =>
          ⟨fun θ : S₀ => y θ.1 - (∑ θ' : S₀, y θ'.1) * (if θ = θ₀' then 1 else 0), by
            change ∑ θ : S₀, (y θ.1 - (∑ θ' : S₀, y θ'.1) * (if θ = θ₀' then 1 else 0)) = 0
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
            simp⟩
        map_add' := fun y₁ y₂ => by
          ext θ; simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          split_ifs <;> ring
        map_smul' := fun c y => by
          ext θ; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
          split_ifs <;> ring }
  let ℓ : (Θ → ℝ) →L[ℝ] ℝ :=
    (a⁻¹ • (L.comp (ContinuousLinearMap.inl ℝ K ℝ))).comp projK
  have h_sup_face : ∀ y : Θ → ℝ, y ∈ stdSimplex ℝ Θ → (∀ θ, x θ = 0 → y θ = 0) →
      g x + ℓ (y - x) ≤ g y := by
    intro y hy_mem hy_zero
    have hsum_eq : ∑ θ : S₀, (y θ.1 - x θ.1) = 0 := by
      have hy_sub : ∑ θ : S₀, y θ.1 = ∑ θ : Θ, y θ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ : Θ => 0 < x θ)]
        have h0 : ∑ θ ∈ Finset.univ.filter (fun θ : Θ => ¬ 0 < x θ), y θ = 0 := by
          refine Finset.sum_eq_zero fun θ hθ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
          exact hy_zero θ (le_antisymm (not_lt.1 hθ) (hx_mem.1 θ))
        rw [h0, add_zero]
        refine (Finset.sum_bij (fun θ hθ => ⟨θ, (Finset.mem_filter.1 hθ).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun θ _ => ⟨θ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, θ.2⟩, rfl⟩)
          (fun _ _ => rfl)).symm
      have hx_sub : ∑ θ : S₀, x θ.1 = ∑ θ : Θ, x θ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ : Θ => 0 < x θ)]
        have h0 : ∑ θ ∈ Finset.univ.filter (fun θ : Θ => ¬ 0 < x θ), x θ = 0 := by
          refine Finset.sum_eq_zero fun θ hθ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
          exact le_antisymm (not_lt.1 hθ) (hx_mem.1 θ)
        rw [h0, add_zero]
        refine (Finset.sum_bij (fun θ hθ => ⟨θ, (Finset.mem_filter.1 hθ).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun θ _ => ⟨θ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, θ.2⟩, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [Finset.sum_sub_distrib, hy_sub, hx_sub, hy_mem.2, hx_mem.2, sub_self]
    let vy : K := ⟨fun θ : S₀ => y θ.1 - x θ.1, hsum_eq⟩
    have hproj : projK (y - x) = vy := by
      ext θ
      change (y θ.1 - x θ.1) - (∑ θ' : S₀, (y θ'.1 - x θ'.1)) * (if θ = θ₀' then 1 else 0) = y θ.1 - x θ.1
      rw [hsum_eq, zero_mul, sub_zero]
    have hTy : x + T vy = y := by
      ext θ
      dsimp [T, vy]
      split_ifs with h
      · ring
      · have hx0 : x θ = 0 := le_antisymm (not_lt.1 h) (hx_mem.1 θ)
        rw [hx0, add_zero]
        exact (hy_zero θ hx0).symm
    have hφ0 : φ 0 = g x := by
      dsimp [φ]; rw [map_zero, add_zero]
    have hℓ_eq : ℓ (y - x) = L (vy, 0) / a := by
      change a⁻¹ * L (projK (y - x), 0) = L (vy, 0) / a
      rw [hproj]; ring
    have ht_ineq : ∀ t : ℝ, 0 < t → t < 1 → g x + ℓ (y - x) ≤ g y := by
      intro t ht0 ht1
      have htvU : t • vy ∈ U := by
        intro θ
        have h1 : x θ.1 + (t • vy).1 θ = (1 - t) * x θ.1 + t * y θ.1 := by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, vy]
          ring
        rw [h1]
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht1) θ.2) (mul_nonneg ht0.le (hy_mem.1 θ.1))
      have hsup := h_sup_U (t • vy) htvU
      have hlin : L (t • vy, 0) / a = t * (L (vy, 0) / a) := by
        have heq : (t • vy, (0 : ℝ)) = t • (vy, (0 : ℝ)) := by ext <;> simp
        rw [heq, map_smul, smul_eq_mul, mul_div_assoc]
      have hφtv : φ (t • vy) ≤ (1 - t) * g x + t * g y := by
        have heq : x + T (t • vy) = (1 - t) • x + t • y := by
          rw [map_smul, ← hTy]
          ext θ
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp [φ]
        rw [heq]
        exact hg.2 hx_mem hy_mem (sub_nonneg.2 ht1.le) ht0.le (by ring)
      rw [hφ0, hlin] at hsup
      rw [hℓ_eq]
      have : t * (L (vy, 0) / a) ≤ t * (g y - g x) := by linarith
      have : L (vy, 0) / a ≤ g y - g x := le_of_mul_le_mul_left this ht0
      linarith
    exact ht_ineq (1 / 2) (by norm_num) (by norm_num)
  have h_ae_ineq : ∀ᵐ a ∂ν, g x + ℓ (f a - x) ≤ g (f a) :=
    hf_face.mono fun a ⟨ha1, ha2⟩ => h_sup_face (f a) ha1 ha2
  have h_lhs_int : Integrable (fun a => g x + ℓ (f a - x)) ν :=
    (integrable_const (g x)).add (ℓ.integrable_comp (hf_int.sub (integrable_const x)))
  have h_int_le := integral_mono_ae h_lhs_int hg_int h_ae_ineq
  have h_lhs_eq : ∫ a, (g x + ℓ (f a - x)) ∂ν = g x := by
    have hadd : ∫ a, (g x + ℓ (f a - x)) ∂ν = (∫ _ : α, g x ∂ν) + ∫ a, ℓ (f a - x) ∂ν :=
      integral_add (integrable_const (g x)) (ℓ.integrable_comp (hf_int.sub (integrable_const x)))
    rw [hadd, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    have h_ell_int : ∫ a, ℓ (f a - x) ∂ν = ℓ (∫ a, (f a - x) ∂ν) :=
      ℓ.integral_comp_comm (hf_int.sub (integrable_const x))
    rw [h_ell_int, integral_sub hf_int (integrable_const x), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self, map_zero, add_zero]
  rwa [h_lhs_eq] at h_int_le

/-! ## Part 2: Finite-grid discretization and Optional Stopping -/

private noncomputable def gridPt (Tbar : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) / (N : ℝ) * Tbar

private lemma gridPt_mono {Tbar : ℝ} (hT : 0 < Tbar) (N : ℕ) :
    Monotone (gridPt Tbar N) := by
  intro j k hjk
  dsimp [gridPt]
  gcongr

private lemma gridPt_self (Tbar : ℝ) {N : ℕ} (hN : 0 < N) :
    gridPt Tbar N N = Tbar := by
  dsimp [gridPt]; rw [div_self (by positivity), one_mul]

private lemma gridPt_mem_T {Tbar : ℝ} (hT : 0 < Tbar) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    gridPt Tbar N k ∈ Icc (0 : ℝ) Tbar := by
  dsimp [gridPt]
  refine ⟨by positivity, ?_⟩
  have hle : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hk)
  exact mul_le_of_le_one_left hT.le hle

private noncomputable def discStopFun (Tbar : ℝ) (N : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => if x ≤ 0 then 0 else Tbar
  | k + 1 =>
      if x ≤ gridPt Tbar N k then discStopFun Tbar N x k
      else if x ≤ gridPt Tbar N (k + 1) then gridPt Tbar N (k + 1)
      else Tbar

private lemma discStopFun_zero {Tbar : ℝ} (hT : 0 ≤ Tbar) (N : ℕ) {x : ℝ} (hx : x ≤ 0) (k : ℕ) :
    discStopFun Tbar N x k = 0 := by
  induction k with
  | zero => simp [discStopFun, hx]
  | succ k ih =>
      have hk0 : (0 : ℝ) ≤ gridPt Tbar N k := by dsimp [gridPt]; positivity
      simp [discStopFun, hx.trans hk0, ih]

private lemma discStopFun_mem_grid {Tbar : ℝ} (_hT : 0 < Tbar) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∀ k ≤ N, ∃ j ≤ N, discStopFun Tbar N x k = gridPt Tbar N j := by
  intro k hk
  induction k with
  | zero =>
      dsimp [discStopFun]
      split_ifs
      · exact ⟨0, hk, by simp [gridPt]⟩
      · exact ⟨N, le_rfl, (gridPt_self Tbar hN).symm⟩
  | succ k ih =>
      dsimp [discStopFun]
      split_ifs with h1 h2
      · exact ih (Nat.le_of_succ_le hk)
      · exact ⟨k + 1, hk, rfl⟩
      · exact ⟨N, le_rfl, (gridPt_self Tbar hN).symm⟩

private lemma discStopFun_spec {Tbar : ℝ} (hT : 0 < Tbar) {N : ℕ} (hN : 0 < N) :
    ∀ k ≤ N, ∀ x, x ≤ gridPt Tbar N k →
      x ≤ discStopFun Tbar N x k ∧ discStopFun Tbar N x k ≤ max 0 x + Tbar / N := by
  intro k hk x hx
  induction k with
  | zero =>
      have hx0 : x ≤ 0 := by simpa [gridPt] using hx
      rw [discStopFun_zero hT.le N hx0 0]
      exact ⟨hx0, by positivity⟩
  | succ k ih =>
      dsimp [discStopFun]
      by_cases hxk : x ≤ gridPt Tbar N k
      · rw [if_pos hxk]
        exact ih (Nat.le_of_succ_le hk) hxk
      · rw [if_neg hxk, if_pos hx]
        have hlt : gridPt Tbar N k < x := not_le.1 hxk
        have hstep : gridPt Tbar N (k + 1) - gridPt Tbar N k = Tbar / N := by
          dsimp [gridPt]
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
          push_cast
          field_simp [hN0]
          ring
        have hnonneg : 0 ≤ x := le_trans (by dsimp [gridPt]; positivity) hlt.le
        refine ⟨hx, ?_⟩
        rw [max_eq_right hnonneg]
        linarith

private lemma discStopFun_ge_of_gt {Tbar : ℝ} (hT : 0 < Tbar) {N : ℕ} (_hN : 0 < N) :
    ∀ k ≤ N, ∀ x, gridPt Tbar N k < x → discStopFun Tbar N x k = Tbar := by
  intro k hk x hx
  induction k with
  | zero =>
      have hx0 : ¬ x ≤ 0 := by
        have h0 : gridPt Tbar N 0 = 0 := by simp [gridPt]
        linarith
      simp [discStopFun, hx0]
  | succ k ih =>
      have hk1 : gridPt Tbar N k < x := lt_of_le_of_lt (gridPt_mono hT N k.le_succ) hx
      simp [discStopFun, hk1.not_ge, hx.not_ge]

private lemma discStopFun_le_iff {Tbar : ℝ} (hT : 0 < Tbar) {N : ℕ} (hN : 0 < N) (t : ℝ)
    (ht0 : 0 ≤ t) (htT : t < Tbar) :
    ∃ j ≤ N, gridPt Tbar N j ≤ t ∧ ∀ x : ℝ, (discStopFun Tbar N x N ≤ t ↔ x ≤ gridPt Tbar N j) := by
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k => gridPt Tbar N k ≤ t
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ _), by simpa [gridPt] using ht0⟩⟩
  let j := S.max' hS_ne
  have hj_mem := Finset.max'_mem S hS_ne
  rw [Finset.mem_filter, Finset.mem_range] at hj_mem
  have hj_le_N : j ≤ N := Nat.lt_succ_iff.1 hj_mem.1
  have hj_le_t : gridPt Tbar N j ≤ t := hj_mem.2
  have hj_max : ∀ k ≤ N, gridPt Tbar N k ≤ t → k ≤ j := fun k hk hkt =>
    Finset.le_max' S k (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), hkt⟩)
  refine ⟨j, hj_le_N, hj_le_t, fun x => ?_⟩
  have hj_lt_N : j < N := by
    by_contra hge
    have hjN : j = N := le_antisymm hj_le_N (not_lt.1 hge)
    have hTN : gridPt Tbar N N = Tbar := by simp [gridPt, hN.ne']
    linarith [hjN ▸ hj_le_t]
  have h_gt_t : t < gridPt Tbar N (j + 1) := by
    by_contra hle
    exact Nat.not_succ_le_self j (hj_max (j + 1) hj_lt_N (not_lt.1 hle))
  have h_exact : ∀ k ≤ N, x ≤ gridPt Tbar N k →
      (discStopFun Tbar N x N = discStopFun Tbar N x k) := by
    intro k hk hxk
    have hstep : ∀ m, k ≤ m → m ≤ N → discStopFun Tbar N x m = discStopFun Tbar N x k := by
      intro m hkm hmN
      induction m with
      | zero =>
          have : k = 0 := Nat.le_zero.1 hkm
          subst this; rfl
      | succ m ihm =>
          rcases eq_or_lt_of_le hkm with rfl | hlt
          · rfl
          · have hkm' : k ≤ m := Nat.lt_succ_iff.1 hlt
            have hxm : x ≤ gridPt Tbar N m := hxk.trans (gridPt_mono hT N hkm')
            rw [discStopFun, if_pos hxm, ihm hkm' (Nat.le_of_succ_le hmN)]
    exact hstep N hk le_rfl
  by_cases hxj : x ≤ gridPt Tbar N j
  · refine ⟨fun _ => hxj, fun _ => ?_⟩
    rw [h_exact j hj_le_N hxj]
    have hj_step : ∀ k ≤ j, x ≤ gridPt Tbar N k → discStopFun Tbar N x k ≤ gridPt Tbar N k := by
      intro k hk hxk
      induction k with
      | zero =>
          have hx0 : x ≤ 0 := by simpa [gridPt] using hxk
          rw [discStopFun_zero hT.le N hx0 0]
          dsimp [gridPt]; positivity
      | succ m ihm =>
          by_cases hxm : x ≤ gridPt Tbar N m
          · rw [discStopFun, if_pos hxm]
            exact (ihm (Nat.le_of_succ_le hk) hxm).trans (gridPt_mono hT N m.le_succ)
          · simp [discStopFun, hxm, hxk]
    exact (hj_step j le_rfl hxj).trans hj_le_t
  · refine ⟨fun hle => ?_, fun h => absurd h hxj⟩
    exfalso
    have hgt_j : gridPt Tbar N j < x := not_le.1 hxj
    by_cases hxT : x ≤ Tbar
    · have h_ge_next : ∀ m ≤ N, j + 1 ≤ m → gridPt Tbar N (j + 1) ≤ discStopFun Tbar N x m := by
        intro m hmN hjm
        induction m with
        | zero => omega
        | succ m ihm =>
            dsimp [discStopFun]
            by_cases hxm : x ≤ gridPt Tbar N m
            · rw [if_pos hxm]
              rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hjm) with hlt | heq
              · exact ihm (Nat.le_of_succ_le hmN) hlt
              · exfalso; rw [← heq] at hxm; exact hxj hxm
            · rw [if_neg hxm]
              split_ifs with hxm1
              · exact gridPt_mono hT N hjm
              · exact (gridPt_mem_T hT hN (Nat.le_of_lt_succ (Nat.lt_succ_of_le hj_lt_N))).2
      have hge := h_ge_next N le_rfl (Nat.succ_le_of_lt hj_lt_N)
      linarith
    · have hTN : discStopFun Tbar N x N = Tbar :=
        discStopFun_ge_of_gt hT hN N le_rfl x (by simpa [gridPt, hN.ne'] using not_le.1 hxT)
      linarith

private noncomputable def discStop {Ω : Type} (Tbar : ℝ) (N : ℕ) (τ : Ω → ℝ) (ω : Ω) : ℝ :=
  discStopFun Tbar N (τ ω) N

private lemma discStop_isStopTime {Θ Ω : Type} [Fintype Θ] [mΩ : MeasurableSpace Ω]
    (M : Model Θ) (hT : 0 < M.Tbar) (N : ℕ) (hN : 0 < N)
    {P : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} (hℱ : IsFiltration mΩ ℱ)
    {τ : Ω → ℝ} (hτ : M.IsStopTime P ℱ τ) :
    M.IsStopTime P ℱ (discStop M.Tbar N τ) := by
  refine ⟨Eventually.of_forall fun ω => ?_, fun t => ?_⟩
  · obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT hN (τ ω) N le_rfl
    rw [discStop, hEq]
    exact gridPt_mem_T hT hN hj
  · by_cases ht0 : t < 0
    · have hemp : {ω | discStop M.Tbar N τ ω ≤ t} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT hN (τ ω) N le_rfl
        rw [discStop, hEq]
        exact ht0.trans_le (gridPt_mem_T hT hN hj).1
      rw [hemp]; exact @MeasurableSet.empty _ (ℱ t)
    · have h0t : 0 ≤ t := not_lt.1 ht0
      by_cases htT : t < M.Tbar
      · obtain ⟨j, -, hj_le, hiff⟩ := discStopFun_le_iff hT hN t h0t htT
        have heq : {ω | discStop M.Tbar N τ ω ≤ t} = {ω | τ ω ≤ gridPt M.Tbar N j} := by
          ext ω; exact hiff (τ ω)
        rw [heq]
        exact hℱ.1 _ _ hj_le _ (hτ.2 (gridPt M.Tbar N j))
      · have huniv : {ω | discStop M.Tbar N τ ω ≤ t} = univ := by
          ext ω; simp only [Set.mem_setOf_eq, mem_univ, iff_true]
          obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hT hN (τ ω) N le_rfl
          rw [discStop, hEq]
          exact (gridPt_mem_T hT hN hj).2.trans (not_lt.1 htT)
        rw [huniv]; exact @MeasurableSet.univ _ (ℱ t)

private lemma optStop_seq {Θ Ω : Type} [Fintype Θ] [mΩ : MeasurableSpace Ω]
    (M : Model Θ) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℝ → MeasurableSpace Ω} (hℱ : IsFiltration mΩ ℱ)
    {μ : ℝ → Ω → (Θ → ℝ)}
    (hmeas_int : ∀ t ∈ M.T, Measurable[ℱ t] (μ t) ∧ Integrable (μ t) P)
    (hmart : ∀ s t, 0 ≤ s → s ≤ t → t ≤ M.Tbar → P[μ t | ℱ s] =ᵐ[P] μ s)
    (N : ℕ) (pts : ℕ → ℝ) (hpts_mono : ∀ k, k < N → pts k ≤ pts (k + 1))
    (hpts_mem : ∀ k ≤ N, pts k ∈ M.T)
    {σ : Ω → ℝ} (hσ_stop : M.IsStopTime P ℱ σ)
    (hσ_range : ∀ ω, ∃ k ≤ N, σ ω = pts k)
    (hσ_ge : ∀ ω, pts 0 ≤ σ ω)
    {B : Set Ω} (hB : MeasurableSet[ℱ (pts 0)] B) :
    ∫ ω in B, μ (σ ω) ω ∂P = ∫ ω in B, μ (pts 0) ω ∂P := by
  classical
  have hpts_le : ∀ j k, j ≤ k → k ≤ N → pts j ≤ pts k := by
    intro j k hjk hkN
    induction hjk with
    | refl => rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hkN)).trans (hpts_mono m (Nat.lt_of_succ_le hkN))
  have hσ_meas : Measurable σ := measurable_of_Iic fun t => hℱ.2 t _ (hσ_stop.2 t)
  let firstIdx : Ω → ℕ := fun ω => Nat.find (hσ_range ω)
  have hfirst_le : ∀ ω, firstIdx ω ≤ N := fun ω => (Nat.find_spec (hσ_range ω)).1
  have hfirst_eq : ∀ ω, σ ω = pts (firstIdx ω) := fun ω => (Nat.find_spec (hσ_range ω)).2
  have hfirst_meas : ∀ j : ℕ, MeasurableSet {ω | firstIdx ω = j} := by
    intro j
    have heq : {ω | firstIdx ω = j} =
        ({ω | σ ω = pts j} ∩ {ω | j ≤ N}) \ ⋃ i < j, {ω | σ ω = pts i} := by
      ext ω
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion,
        exists_prop, not_exists, not_and]
      constructor
      · intro hj
        subst hj
        refine ⟨⟨hfirst_eq ω, hfirst_le ω⟩, fun i hi => ?_⟩
        intro hσi
        have hiN : i ≤ N := hi.le.trans (hfirst_le ω)
        exact absurd (Nat.find_min (hσ_range ω) hi) (not_not.2 ⟨hiN, hσi⟩)
      · rintro ⟨⟨hσj, hjN⟩, hmin⟩
        exact le_antisymm (Nat.find_min' (hσ_range ω) ⟨hjN, hσj⟩)
          (le_of_not_gt fun hlt => hmin _ hlt (hfirst_eq ω))
    rw [heq]
    refine ((hσ_meas (measurableSet_singleton _)).inter (MeasurableSet.const _)).diff ?_
    exact MeasurableSet.biUnion (Set.finite_lt_nat j).countable fun i _ => hσ_meas (measurableSet_singleton _)
  have hint_min : ∀ k ≤ N, Integrable (fun ω => μ (min (σ ω) (pts k)) ω) P := by
    intro k hk
    have hsum_eq : (fun ω => μ (min (σ ω) (pts k)) ω) =
        fun ω => ∑ j ∈ Finset.range (N + 1),
          ({ω | firstIdx ω = j}).indicator (fun ω' => μ (min (pts j) (pts k)) ω') ω := by
      ext ω
      have hidx_mem : firstIdx ω ∈ Finset.range (N + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (hfirst_le ω))
      rw [Finset.sum_eq_single (firstIdx ω)]
      · simp [Set.indicator_of_mem, hfirst_eq ω]
      · intro j _ hjne
        simp [Set.indicator_of_notMem, Ne.symm hjne]
      · intro hnot; exact absurd hidx_mem hnot
    rw [hsum_eq]
    refine integrable_finsetSum _ fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hmin_mem : min (pts j) (pts k) ∈ M.T := by
      rcases le_total (pts j) (pts k) with h | h
      · rw [min_eq_left h]; exact hpts_mem j hjN
      · rw [min_eq_right h]; exact hpts_mem k hk
    exact (hmeas_int _ hmin_mem).2.indicator (hfirst_meas j)
  have hstep : ∀ m ≤ N, ∫ ω in B, μ (min (σ ω) (pts m)) ω ∂P = ∫ ω in B, μ (pts 0) ω ∂P := by
    intro m hm
    induction m with
    | zero =>
        congr 1; ext ω
        rw [min_eq_right (hσ_ge ω)]
    | succ m ih =>
        have hmN : m ≤ N := Nat.le_of_succ_le hm
        have hstep_eq : ∫ ω in B, μ (min (σ ω) (pts (m + 1))) ω ∂P =
            ∫ ω in B, μ (min (σ ω) (pts m)) ω ∂P := by
          let A_le : Set Ω := {ω | σ ω ≤ pts m}
          let A_gt : Set Ω := {ω | pts m < σ ω}
          have hA_le_meas : MeasurableSet[ℱ (pts m)] A_le := hσ_stop.2 (pts m)
          have hA_gt_meas : MeasurableSet[ℱ (pts m)] A_gt := by
            convert hA_le_meas.compl using 1; ext ω; simp [A_le, A_gt]
          have hB_m : MeasurableSet[ℱ (pts m)] B :=
            hℱ.1 (pts 0) (pts m) (hpts_le 0 m (Nat.zero_le m) hmN) B hB
          have hBA_le : MeasurableSet (B ∩ A_le) := hℱ.2 _ _ (hB_m.inter hA_le_meas)
          have hBA_gt : MeasurableSet (B ∩ A_gt) := hℱ.2 _ _ (hB_m.inter hA_gt_meas)
          have hdisj : Disjoint (B ∩ A_le) (B ∩ A_gt) := by
            rw [Set.disjoint_left]
            rintro ω ⟨_, (h1 : σ ω ≤ pts m)⟩ ⟨_, (h2 : pts m < σ ω)⟩
            exact not_le.2 h2 h1
          have hunion : B = (B ∩ A_le) ∪ (B ∩ A_gt) := by
            ext ω; simp only [mem_union, mem_inter_iff, Set.mem_setOf_eq, A_le, A_gt]
            by_cases h : σ ω ≤ pts m <;> simp [h, not_le.1]
          have h_split1 : ∫ ω in B, μ (min (σ ω) (pts (m + 1))) ω ∂P =
              (∫ ω in B ∩ A_le, μ (min (σ ω) (pts (m + 1))) ω ∂P) +
              (∫ ω in B ∩ A_gt, μ (min (σ ω) (pts (m + 1))) ω ∂P) := by
            nth_rw 1 [hunion]
            exact setIntegral_union hdisj hBA_gt (hint_min (m + 1) hm).integrableOn
              (hint_min (m + 1) hm).integrableOn
          have h_split2 : ∫ ω in B, μ (min (σ ω) (pts m)) ω ∂P =
              (∫ ω in B ∩ A_le, μ (min (σ ω) (pts m)) ω ∂P) +
              (∫ ω in B ∩ A_gt, μ (min (σ ω) (pts m)) ω ∂P) := by
            nth_rw 1 [hunion]
            exact setIntegral_union hdisj hBA_gt (hint_min m hmN).integrableOn
              (hint_min m hmN).integrableOn
          have h_le_eq : ∫ ω in B ∩ A_le, μ (min (σ ω) (pts (m + 1))) ω ∂P =
              ∫ ω in B ∩ A_le, μ (min (σ ω) (pts m)) ω ∂P := by
            refine setIntegral_congr_fun hBA_le fun ω hω => ?_
            have h1 : σ ω ≤ pts m := hω.2
            have h2 : σ ω ≤ pts (m + 1) := h1.trans (hpts_mono m hm)
            rw [min_eq_left h2, min_eq_left h1]
          have h_gt_eq1 : ∫ ω in B ∩ A_gt, μ (min (σ ω) (pts (m + 1))) ω ∂P =
              ∫ ω in B ∩ A_gt, μ (pts (m + 1)) ω ∂P := by
            refine setIntegral_congr_fun hBA_gt fun ω hω => ?_
            have hgt : pts m < σ ω := hω.2
            obtain ⟨j, hjN, hj⟩ := hσ_range ω
            have hmj : m + 1 ≤ j := by
              by_contra hlt
              have hjm : j ≤ m := Nat.lt_succ_iff.1 (not_le.1 hlt)
              exact not_le.2 hgt (hj ▸ hpts_le j m hjm hmN)
            rw [min_eq_right (hj ▸ hpts_le (m + 1) j hmj hjN)]
          have h_gt_eq2 : ∫ ω in B ∩ A_gt, μ (min (σ ω) (pts m)) ω ∂P =
              ∫ ω in B ∩ A_gt, μ (pts m) ω ∂P := by
            refine setIntegral_congr_fun hBA_gt fun ω hω => ?_
            rw [min_eq_right hω.2.le]
          have h_mart_eq : ∫ ω in B ∩ A_gt, μ (pts (m + 1)) ω ∂P =
              ∫ ω in B ∩ A_gt, μ (pts m) ω ∂P := by
            have hce := setIntegral_condExp (hℱ.2 (pts m)) (hmeas_int _ (hpts_mem (m + 1) hm)).2
              (hB_m.inter hA_gt_meas)
            rw [← hce]
            refine setIntegral_congr_ae hBA_gt ?_
            filter_upwards [hmart (pts m) (pts (m + 1)) (hpts_mem m hmN).1 (hpts_mono m hm)
              (hpts_mem (m + 1) hm).2] with ω hω _
            exact hω
          rw [h_split1, h_split2, h_le_eq, h_gt_eq1, h_gt_eq2, h_mart_eq]
        rw [hstep_eq, ih hmN]
  have hN := hstep N le_rfl
  convert hN using 2
  ext ω
  obtain ⟨k, hkN, hk⟩ := hσ_range ω
  rw [min_eq_left (hk ▸ hpts_le k N hkN le_rfl)]

/-! ## Part 3: Direction 1 (`feasible + obedient → InDeltaMu0 ∧ OCC`) -/

private lemma min_stop_isStopTime {Θ Ω : Type} [Fintype Θ] [MeasurableSpace Ω]
    (M : Model Θ) {P : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω}
    {τ : Ω → ℝ} (hτ : M.IsStopTime P ℱ τ) {t : ℝ} (ht : t ∈ M.T) :
    M.IsStopTime P ℱ (fun ω => min (τ ω) t) := by
  refine ⟨hτ.1.mono fun ω hω => ?_, fun s => ?_⟩
  · rcases le_total (τ ω) t with h | h
    · simpa [min_eq_left h] using hω
    · simpa [min_eq_right h] using ht
  · by_cases hts : t ≤ s
    · have huniv : {ω | min (τ ω) t ≤ s} = univ := by
        ext ω; simp [min_le_of_right_le hts]
      rw [huniv]; exact @MeasurableSet.univ _ (ℱ s)
    · have hst : s < t := not_le.1 hts
      have heq : {ω | min (τ ω) t ≤ s} = {ω | τ ω ≤ s} := by
        ext ω; simp only [Set.mem_setOf_eq, min_le_iff]
        exact ⟨fun h => h.resolve_right (not_le.2 hst), Or.inl⟩
      rw [heq]; exact hτ.2 s

private lemma max_const_isStopTime {Θ Ω : Type} [Fintype Θ] [MeasurableSpace Ω]
    (M : Model Θ) {P : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω}
    {σ : Ω → ℝ} (hσ : M.IsStopTime P ℱ σ) {t : ℝ} (ht : t ∈ M.T) :
    M.IsStopTime P ℱ (fun ω => max t (σ ω)) := by
  refine ⟨hσ.1.mono fun ω hω => ?_, fun s => ?_⟩
  · rcases le_total t (σ ω) with h | h
    · simpa [max_eq_right h] using hω
    · simpa [max_eq_left h] using ht
  · by_cases hts : t ≤ s
    · have heq : {ω | max t (σ ω) ≤ s} = {ω | σ ω ≤ s} := by
        ext ω; simp [hts]
      rw [heq]; exact hσ.2 s
    · have hemp : {ω | max t (σ ω) ≤ s} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.1 hts) (le_max_left _ _)
      rw [hemp]; exact @MeasurableSet.empty _ (ℱ s)

private lemma feasible_bound_simplex {Θ : Type} [Fintype Θ] (μ : Θ → ℝ)
    (hμ : μ ∈ stdSimplex ℝ Θ) (θ : Θ) : ‖μ θ‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hμ.1 θ)]
  exact (Finset.single_le_sum (fun θ' _ => hμ.1 θ') (Finset.mem_univ θ)).trans hμ.2.le

private lemma lemma_3_part1 {Θ Ω : Type} [Fintype Θ] [mΩ : MeasurableSpace Ω]
    (M : Model Θ) (hM : M.Standing)
    (P : Measure Ω) (ℱ : ℝ → MeasurableSpace Ω) (μ : ℝ → Ω → (Θ → ℝ)) (τ : Ω → ℝ)
    (hfeas : M.IsFeasible P ℱ μ) (hobed : M.IsObedient P ℱ μ τ) :
    M.InDeltaMu0 (outcome P μ τ) ∧ M.OCC (outcome P μ τ) := by
  rcases hfeas with ⟨hP, hℱ, hpath, hmeas_int, hmart, hprior⟩
  rcases hobed with ⟨hτ_stop, hτ_opt⟩
  have hτ_meas : Measurable τ := measurable_of_Iic fun t => hℱ.2 t _ (hτ_stop.2 t)
  have hτ_T : ∀ᵐ ω ∂P, τ ω ∈ M.T := hτ_stop.1
  -- Discretization μ (discStop M.Tbar (n + 1) τ ω) ω converges a.e. to μ (τ ω) ω
  have hdisc_ae_tend : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => μ (discStop M.Tbar (n + 1) τ ω) ω) atTop (𝓝 (μ (τ ω) ω)) := by
    filter_upwards [hτ_T, hpath] with ω hωT ⟨_, hcadlag⟩
    rcases eq_or_lt_of_le hωT.2 with htop | hlt
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have hN : 0 < n + 1 := Nat.succ_pos n
      have hEq : discStop M.Tbar (n + 1) τ ω = M.Tbar := by
        obtain ⟨j, hj, hgj⟩ := discStopFun_mem_grid hM.Tbar_pos hN M.Tbar (n + 1) le_rfl
        have hspec := discStopFun_spec hM.Tbar_pos hN (n + 1) le_rfl M.Tbar (gridPt_self M.Tbar hN).symm.le
        have hleT : discStopFun M.Tbar (n + 1) M.Tbar (n + 1) ≤ M.Tbar := by
          rw [hgj]; exact (gridPt_mem_T hM.Tbar_pos hN hj).2
        rw [discStop, htop]
        exact le_antisymm hleT hspec.1
      simp [hEq, htop]
    · have hrc : ContinuousWithinAt (fun t => μ t ω) (Ici (τ ω)) (τ ω) :=
        hcadlag.1 (τ ω) ⟨hωT.1, hlt⟩
      have h_in : ∀ n : ℕ, discStop M.Tbar (n + 1) τ ω ∈ Ici (τ ω) := fun n => by
        have hN : 0 < n + 1 := Nat.succ_pos n
        have hleN : τ ω ≤ gridPt M.Tbar (n + 1) (n + 1) := by
          rw [gridPt_self M.Tbar hN]; exact hωT.2
        exact (discStopFun_spec hM.Tbar_pos hN (n + 1) le_rfl (τ ω) hleN).1
      have h_tend_t : Tendsto (fun n : ℕ => discStop M.Tbar (n + 1) τ ω) atTop (𝓝[Ici (τ ω)] (τ ω)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall h_in)
        refine Metric.tendsto_atTop.2 fun ε hε => ?_
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hε hM.Tbar_pos)
        refine ⟨N₀, fun n hn => ?_⟩
        have hN : 0 < n + 1 := Nat.succ_pos n
        have hleN : τ ω ≤ gridPt M.Tbar (n + 1) (n + 1) := by
          rw [gridPt_self M.Tbar hN]; exact hωT.2
        have hspec := discStopFun_spec hM.Tbar_pos hN (n + 1) le_rfl (τ ω) hleN
        have h1 : τ ω ≤ discStop M.Tbar (n + 1) τ ω := hspec.1
        have h2 : discStop M.Tbar (n + 1) τ ω ≤ τ ω + M.Tbar / (n + 1 : ℝ) := by
          simpa [discStop, max_eq_right hωT.1] using hspec.2
        have hdiv : M.Tbar / (n + 1 : ℝ) < ε := by
          have hle_n : (N₀ : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle_n
          have hlt' : 1 / ((n : ℝ) + 1) < ε / M.Tbar := lt_of_le_of_lt hinv hN₀
          rw [lt_div_iff₀ hM.Tbar_pos, one_div_mul_eq_div] at hlt'
          exact hlt'
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
        linarith
      exact hrc.tendsto.comp h_tend_t
  have hdisc_meas : ∀ n : ℕ, Measurable (fun ω => μ (discStop M.Tbar (n + 1) τ ω) ω) := by
    intro n
    have hN : 0 < n + 1 := Nat.succ_pos n
    have hσ_stop := discStop_isStopTime M hM.Tbar_pos (n + 1) hN hℱ hτ_stop
    have hσ_meas : Measurable (discStop M.Tbar (n + 1) τ) :=
      measurable_of_Iic fun t => hℱ.2 t _ (hσ_stop.2 t)
    intro s hs
    have hpre : (fun ω => μ (discStop M.Tbar (n + 1) τ ω) ω) ⁻¹' s =
        ⋃ k ∈ Finset.range (n + 2),
          ({ω | discStop M.Tbar (n + 1) τ ω = gridPt M.Tbar (n + 1) k} ∩
            {ω | μ (gridPt M.Tbar (n + 1) k) ω ∈ s}) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, Finset.mem_range, mem_inter_iff, Set.mem_setOf_eq, exists_prop]
      constructor
      · intro hω
        obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hM.Tbar_pos hN (τ ω) (n + 1) le_rfl
        exact ⟨j, Nat.lt_succ_of_le hj, hEq, by simpa [discStop, hEq] using hω⟩
      · rintro ⟨k, -, hEq, hω⟩
        simpa [hEq] using hω
    rw [hpre]
    refine MeasurableSet.biUnion (Finset.finite_toSet _).countable fun k hk => ?_
    have hkN : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact (hσ_meas (measurableSet_singleton _)).inter
      (hℱ.2 _ _ ((hmeas_int _ (gridPt_mem_T hM.Tbar_pos hN hkN)).1 hs))
  have hμτ_aemeas : AEMeasurable (fun ω => μ (τ ω) ω) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hdisc_meas n).aemeasurable) hdisc_ae_tend
  have hφ_aemeas : AEMeasurable (fun ω => (μ (τ ω) ω, τ ω)) P :=
    hμτ_aemeas.prodMk hτ_meas.aemeasurable
  have hprob_out : IsProbabilityMeasure (outcome P μ τ) :=
    Measure.isProbabilityMeasure_map hφ_aemeas
  have hμτ_mem : ∀ᵐ ω ∂P, μ (τ ω) ω ∈ stdSimplex ℝ Θ := by
    filter_upwards [hτ_T, hpath] with ω hωT ⟨hsim, _⟩
    exact hsim (τ ω) hωT
  have hμτ_int : Integrable (fun ω => μ (τ ω) ω) P := by
    refine Integrable.of_bound hμτ_aemeas.aestronglyMeasurable 1 ?_
    filter_upwards [hμτ_mem] with ω hω
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro θ
    exact feasible_bound_simplex _ hω θ
  have hdisc_int_all : ∀ n : ℕ, Integrable (fun ω => μ (discStop M.Tbar (n + 1) τ ω) ω) P := by
    intro n
    have hN : 0 < n + 1 := Nat.succ_pos n
    refine Integrable.of_bound (hdisc_meas n).aestronglyMeasurable 1 ?_
    filter_upwards [hpath] with ω ⟨hsim, _⟩
    obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hM.Tbar_pos hN (τ ω) (n + 1) le_rfl
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro θ
    rw [discStop, hEq]
    exact feasible_bound_simplex _ (hsim _ (gridPt_mem_T hM.Tbar_pos hN hj)) θ
  -- Convergence of set integrals on any measurable B ⊆ Ω
  have h_setInt_lim : ∀ B : Set Ω, MeasurableSet B →
      Tendsto (fun n : ℕ => ∫ ω in B, μ (discStop M.Tbar (n + 1) τ ω) ω ∂P)
        atTop (𝓝 (∫ ω in B, μ (τ ω) ω ∂P)) := by
    intro B hB
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hdisc_meas n).aestronglyMeasurable.restrict)
      (integrableOn_const (hs := measure_ne_top P B)) ?_ ?_
    · intro n
      refine ae_restrict_of_ae (hpath.mono fun ω ⟨hsim, _⟩ => ?_)
      have hN : 0 < n + 1 := Nat.succ_pos n
      obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hM.Tbar_pos hN (τ ω) (n + 1) le_rfl
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro θ
      rw [discStop, hEq]
      exact feasible_bound_simplex _ (hsim _ (gridPt_mem_T hM.Tbar_pos hN hj)) θ
    · exact ae_restrict_of_ae hdisc_ae_tend
  -- Part 1a: InDeltaMu0 (outcome P μ τ)
  have hD_meas : MeasurableSet M.D := ((isClosed_stdSimplex ℝ Θ).prod isClosed_Icc).measurableSet
  have h_inDelta : M.InDeltaMu0 (outcome P μ τ) := by
    refine ⟨hprob_out, ?_, fun θ => ?_⟩
    · rw [outcome, Measure.map_apply_of_aemeasurable hφ_aemeas hD_meas.compl]
      have hcomp : (fun ω : Ω => (μ (τ ω) ω, τ ω)) ⁻¹' M.Dᶜ = {ω : Ω | ¬ (μ (τ ω) ω, τ ω) ∈ M.D} := rfl
      rw [hcomp, ← ae_iff]
      filter_upwards [hμτ_mem, hτ_T] with ω hμω hτω
      simp [Model.D, hμω, hτω]
    · have heval_lim : Tendsto (fun n : ℕ => (∫ ω, μ (discStop M.Tbar (n + 1) τ ω) ω ∂P) θ)
          atTop (𝓝 ((∫ ω, μ (τ ω) ω ∂P) θ)) := by
        have ht := (continuous_apply θ).continuousAt.tendsto.comp (h_setInt_lim univ MeasurableSet.univ)
        simpa only [setIntegral_univ, Function.comp_def] using ht
      have heval_const : ∀ n : ℕ, (∫ ω, μ (discStop M.Tbar (n + 1) τ ω) ω ∂P) θ = M.μ0 θ := by
        intro n
        have hN : 0 < n + 1 := Nat.succ_pos n
        have hopt := optStop_seq M hℱ hmeas_int hmart (n + 1) (gridPt M.Tbar (n + 1))
          (fun k _ => gridPt_mono hM.Tbar_pos (n + 1) k.le_succ)
          (fun k hk => gridPt_mem_T hM.Tbar_pos hN hk)
          (discStop_isStopTime M hM.Tbar_pos (n + 1) hN hℱ hτ_stop)
          (fun ω => discStopFun_mem_grid hM.Tbar_pos hN (τ ω) (n + 1) le_rfl)
          (fun ω => by
            obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hM.Tbar_pos hN (τ ω) (n + 1) le_rfl
            have h0 : gridPt M.Tbar (n + 1) 0 = 0 := by simp [gridPt]
            rw [h0, discStop, hEq]
            exact (gridPt_mem_T hM.Tbar_pos hN hj).1)
          (@MeasurableSet.univ _ (ℱ (gridPt M.Tbar (n + 1) 0)))
        have h0 : gridPt M.Tbar (n + 1) 0 = 0 := by simp [gridPt]
        simp only [setIntegral_univ, h0] at hopt
        rw [hopt, hprior]
      have h_eq : (∫ ω, μ (τ ω) ω ∂P) θ = M.μ0 θ :=
        tendsto_nhds_unique heval_lim (tendsto_const_nhds.congr fun n => (heval_const n).symm)
      have hmap_int : ∫ p, p.1 θ ∂(outcome P μ τ) = ∫ ω, μ (τ ω) ω θ ∂P := by
        rw [outcome]
        refine integral_map hφ_aemeas ?_
        exact ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
      have hproj : (∫ ω, μ (τ ω) ω ∂P) θ = ∫ ω, μ (τ ω) ω θ ∂P := by
        have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integral_comp_comm hμτ_int
        simpa using this.symm
      rw [hmap_int, ← hproj, h_eq]
  -- Part 1b: OCC (outcome P μ τ)
  have h_occ : M.OCC (outcome P μ τ) := by
    intro t ht
    have htT : t ∈ M.T := ⟨ht.1, ht.2.le⟩
    let A : Set Ω := {ω | t < τ ω}
    have hA_ℱt : MeasurableSet[ℱ t] A := by
      convert (hτ_stop.2 t).compl using 1; ext ω; simp [A]
    have hA_meas : MeasurableSet A := hℱ.2 t A hA_ℱt
    have h_out_set : outcome P μ τ {p | t < p.2} = P A := by
      rw [outcome, Measure.map_apply_of_aemeasurable hφ_aemeas (measurableSet_lt measurable_const measurable_snd)]
      rfl
    have hUτ_int : Integrable (fun ω => M.U (μ (τ ω) ω) (τ ω)) P := by
      obtain ⟨CU, hCU⟩ := hM.U_bdd
      refine Integrable.of_bound (hM.U_meas.comp_aemeasurable hφ_aemeas).aestronglyMeasurable CU ?_
      filter_upwards [hμτ_mem, hτ_T] with ω hμω hτω
      exact hCU (μ (τ ω) ω, τ ω) ⟨hμω, hτω⟩
    have hUt_int : Integrable (fun ω => M.U (μ t ω) t) P := by
      obtain ⟨CU, hCU⟩ := hM.U_bdd
      have hm : Measurable (fun ω => M.U (μ t ω) t) :=
        hM.U_meas.comp (((hmeas_int t htT).1.mono (hℱ.2 t) le_rfl).prodMk measurable_const)
      refine Integrable.of_bound hm.aestronglyMeasurable CU ?_
      filter_upwards [hpath] with ω ⟨hsim, _⟩
      exact hCU (μ t ω, t) ⟨hsim t htT, htT⟩
    by_cases hPA : P A = 0
    · have hout0 : outcome P μ τ {p | t < p.2} = 0 := h_out_set.trans hPA
      have hcv0 : M.contValue (outcome P μ τ) t = 0 := by
        dsimp [Model.contValue]
        rw [Measure.restrict_eq_zero.2 hout0, integral_zero_measure]
      have hcb0 : contBelief (outcome P μ τ) t = 0 := by
        ext θ
        dsimp [contBelief]
        rw [Measure.restrict_eq_zero.2 hout0, integral_zero_measure]
      simp [Model.slack, hcv0, hcb0, Model.Uhom]
    · have hPA_pos : 0 < P A := pos_iff_ne_zero.2 hPA
      have hp_pos : 0 < P.real A := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hPA (measure_ne_top P A)
      -- Optional stopping: ∫_{ω ∈ A} μ (τ ω) ω ∂P = ∫_{ω ∈ A} μ t ω ∂P
      have h_int_A : ∫ ω in A, μ (τ ω) ω ∂P = ∫ ω in A, μ t ω ∂P := by
        have h_lim := h_setInt_lim A hA_meas
        have h_const : ∀ n : ℕ, ∫ ω in A, μ (discStop M.Tbar (n + 1) τ ω) ω ∂P =
            ∫ ω in A, μ t ω ∂P := by
          intro n
          have hN : 0 < n + 1 := Nat.succ_pos n
          let σ_n : Ω → ℝ := fun ω => max t (discStop M.Tbar (n + 1) τ ω)
          let pts : ℕ → ℝ := fun k => max t (gridPt M.Tbar (n + 1) k)
          have hpts_0 : pts 0 = t := by
            have h0 : gridPt M.Tbar (n + 1) 0 = 0 := by simp [gridPt]
            simp [pts, h0, ht.1]
          have hopt := optStop_seq M hℱ hmeas_int hmart (n + 1) pts
            (fun k _ => max_le_max_left t (gridPt_mono hM.Tbar_pos (n + 1) k.le_succ))
            (fun k hk => by
              rcases le_total t (gridPt M.Tbar (n + 1) k) with h | h
              · dsimp [pts]; rw [max_eq_right h]; exact gridPt_mem_T hM.Tbar_pos hN hk
              · dsimp [pts]; rw [max_eq_left h]; exact htT)
            (max_const_isStopTime M (discStop_isStopTime M hM.Tbar_pos (n + 1) hN hℱ hτ_stop) htT)
            (fun ω => by
              obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hM.Tbar_pos hN (τ ω) (n + 1) le_rfl
              exact ⟨j, hj, by simp [σ_n, pts, discStop, hEq]⟩)
            (fun ω => by
              obtain ⟨j, hj, hEq⟩ := discStopFun_mem_grid hM.Tbar_pos hN (τ ω) (n + 1) le_rfl
              have h0 : gridPt M.Tbar (n + 1) 0 = 0 := by simp [gridPt]
              have hge0 : 0 ≤ gridPt M.Tbar (n + 1) j := (gridPt_mem_T hM.Tbar_pos hN hj).1
              dsimp [pts, σ_n]
              rw [discStop, hEq, h0, max_eq_left ht.1]
              exact le_max_left _ _)
            (by rw [hpts_0]; exact hA_ℱt)
          rw [hpts_0] at hopt
          rw [← hopt]
          refine setIntegral_congr_ae hA_meas ?_
          filter_upwards [hτ_T] with ω hωT hωA
          have hleN : τ ω ≤ gridPt M.Tbar (n + 1) (n + 1) := by
            rw [gridPt_self M.Tbar hN]; exact hωT.2
          have hle_disc : τ ω ≤ discStop M.Tbar (n + 1) τ ω :=
            (discStopFun_spec hM.Tbar_pos hN (n + 1) le_rfl (τ ω) hleN).1
          have ht_le : t ≤ discStop M.Tbar (n + 1) τ ω := (hωA : t < τ ω).le.trans hle_disc
          simp [σ_n, max_eq_right ht_le]
        exact tendsto_nhds_unique h_lim (tendsto_const_nhds.congr fun n => (h_const n).symm)
      -- Conditional probability space PA = (P A)⁻¹ • P.restrict A
      let PA : Measure Ω := (P A)⁻¹ • P.restrict A
      have hPA_prob : IsProbabilityMeasure PA := ⟨by
        simp [PA, Measure.smul_apply, Measure.restrict_apply_univ,
          ENNReal.inv_mul_cancel hPA (measure_ne_top P A)]⟩
      have hμt_int_PA : Integrable (fun ω => μ t ω) PA :=
        (hmeas_int t htT).2.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hPA)
      have hUt_int_PA : Integrable (fun ω => M.U (μ t ω) t) PA :=
        hUt_int.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hPA)
      have h_cb_eq : contBelief (outcome P μ τ) t = P.real A • ∫ ω, μ t ω ∂PA := by
        ext θ
        have hmap_set : ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, p.1 θ ∂(outcome P μ τ) =
            ∫ ω in A, μ (τ ω) ω θ ∂P := by
          rw [outcome]
          refine setIntegral_map (measurableSet_lt measurable_const measurable_snd) ?_ hφ_aemeas
          exact ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable
        have h_proj1 : ∫ ω in A, μ (τ ω) ω θ ∂P = (∫ ω in A, μ (τ ω) ω ∂P) θ := by
          have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integral_comp_comm
            (hμτ_int.integrableOn (s := A))
          simpa using this
        have h_proj2 : ∫ ω in A, μ t ω θ ∂P = (∫ ω in A, μ t ω ∂P) θ := by
          have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integral_comp_comm
            ((hmeas_int t htT).2.integrableOn (s := A))
          simpa using this
        have h_pa : ∫ ω, μ t ω ∂PA = (P.real A)⁻¹ • ∫ ω in A, μ t ω ∂P := by
          simp [PA, integral_smul_measure, measureReal_def, ENNReal.toReal_inv]
        dsimp [contBelief]
        rw [hmap_set, h_proj1, h_int_A, ← h_proj2, h_pa]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [h_proj2, mul_inv_cancel_left₀ hp_pos.ne']
      have h_ae_PA : ∀ᵐ ω ∂PA, μ t ω ∈ stdSimplex ℝ Θ := by
        rw [ae_iff]
        have hnull : P (A ∩ {ω | ¬ μ t ω ∈ stdSimplex ℝ Θ}) = 0 :=
          measure_mono_null Set.inter_subset_right (ae_iff.1 (hpath.mono fun ω ⟨hsim, _⟩ => hsim t htT))
        simp [PA, Measure.smul_apply, Measure.restrict_apply' hA_meas, Set.inter_comm, hnull]
      have h_sum_cb : ∑ θ, contBelief (outcome P μ τ) t θ = P.real A := by
        rw [h_cb_eq]
        have hx_mem : (∫ ω, μ t ω ∂PA) ∈ stdSimplex ℝ Θ :=
          (convex_stdSimplex ℝ Θ).integral_mem (isClosed_stdSimplex ℝ Θ) h_ae_PA hμt_int_PA
        simp [← Finset.mul_sum, hx_mem.2]
      have h_uhom : M.Uhom (contBelief (outcome P μ τ) t) t =
          P.real A * M.U (∫ ω, μ t ω ∂PA) t := by
        rw [Model.Uhom, if_neg (by rw [h_sum_cb]; exact hp_pos.ne'), h_sum_cb, h_cb_eq,
          smul_smul, inv_mul_cancel₀ hp_pos.ne', one_smul]
      have h_jensen : M.U (∫ ω, μ t ω ∂PA) t ≤ ∫ ω, M.U (μ t ω) t ∂PA :=
        convexOn_stdSimplex_integral_le (hM.U_convex t htT) h_ae_PA hμt_int_PA hUt_int_PA
      have h_jensen_P : P.real A * M.U (∫ ω, μ t ω ∂PA) t ≤ ∫ ω in A, M.U (μ t ω) t ∂P := by
        have h_pa_U : ∫ ω, M.U (μ t ω) t ∂PA = (P.real A)⁻¹ * ∫ ω in A, M.U (μ t ω) t ∂P := by
          simp [PA, integral_smul_measure, measureReal_def, ENNReal.toReal_inv, smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (h_jensen.trans_eq h_pa_U) hp_pos.le
        rwa [mul_inv_cancel_left₀ hp_pos.ne'] at h1
      -- Obedience of min τ t gives ∫_A U(μ_t, t) ≤ ∫_A U(μ_τ, τ)
      have h_obed_min : ∫ ω in A, M.U (μ t ω) t ∂P ≤ ∫ ω in A, M.U (μ (τ ω) ω) (τ ω) ∂P := by
        have hstop_min := hτ_opt (fun ω => min (τ ω) t) (min_stop_isStopTime M hτ_stop htT)
        have hA_le : MeasurableSet Aᶜ := hA_meas.compl
        have hdisj : Disjoint Aᶜ A := disjoint_compl_left
        have hunion : (univ : Set Ω) = Aᶜ ∪ A := (compl_union_self A).symm
        have h_min_int : Integrable (fun ω => M.U (μ (min (τ ω) t) ω) (min (τ ω) t)) P := by
          have heq : (fun ω => M.U (μ (min (τ ω) t) ω) (min (τ ω) t)) =
              fun ω => ({ω | τ ω ≤ t}.indicator (fun ω' => M.U (μ (τ ω') ω') (τ ω')) ω +
                {ω | τ ω ≤ t}ᶜ.indicator (fun ω' => M.U (μ t ω') t) ω) := by
            ext ω
            by_cases h : τ ω ≤ t
            · simp [min_eq_left h, Set.indicator_of_mem, Set.indicator_of_notMem, h]
            · simp [min_eq_right (not_le.1 h).le, Set.indicator_of_mem, Set.indicator_of_notMem, h]
          rw [heq]
          exact (hUτ_int.indicator (hℱ.2 t _ (hτ_stop.2 t))).add
            (hUt_int.indicator (hℱ.2 t _ (hτ_stop.2 t)).compl)
        have h1 : M.stopValueU P μ (fun ω => min (τ ω) t) =
            (∫ ω in Aᶜ, M.U (μ (τ ω) ω) (τ ω) ∂P) + ∫ ω in A, M.U (μ t ω) t ∂P := by
          rw [Model.stopValueU, ← setIntegral_univ, hunion,
            setIntegral_union hdisj hA_meas h_min_int.integrableOn h_min_int.integrableOn]
          congr 1
          · refine setIntegral_congr_fun hA_le fun ω hω => ?_
            have hle : τ ω ≤ t := not_lt.1 hω
            rw [min_eq_left hle]
          · refine setIntegral_congr_fun hA_meas fun ω hω => ?_
            rw [min_eq_right (hω : t < τ ω).le]
        have h2 : M.stopValueU P μ τ =
            (∫ ω in Aᶜ, M.U (μ (τ ω) ω) (τ ω) ∂P) + ∫ ω in A, M.U (μ (τ ω) ω) (τ ω) ∂P := by
          rw [Model.stopValueU, ← setIntegral_univ, hunion,
            setIntegral_union hdisj hA_meas hUτ_int.integrableOn hUτ_int.integrableOn]
        linarith
      have h_cv_eq : M.contValue (outcome P μ τ) t = ∫ ω in A, M.U (μ (τ ω) ω) (τ ω) ∂P := by
        rw [Model.contValue, outcome]
        refine setIntegral_map (measurableSet_lt measurable_const measurable_snd) ?_ hφ_aemeas
        exact hM.U_meas.aestronglyMeasurable
      rw [Model.slack, h_uhom, h_cv_eq]
      linarith
  exact ⟨h_inDelta, h_occ⟩

/-! ## Part 4: Direction 2 (`InDeltaMu0 f ∧ OCC f → simple recommendation feasible, obedient, outcome = f`) -/

private lemma simpleFiltration_atom {Θ : Type} (f : Measure ((Θ → ℝ) × ℝ)) (s : ℝ)
    {A : Set ((Θ → ℝ) × ℝ)} (hA : MeasurableSet[simpleFiltration f s] A) :
    ({ω : (Θ → ℝ) × ℝ | s < ω.2} ⊆ A) ∨ Disjoint {ω : (Θ → ℝ) × ℝ | s < ω.2} A := by
  let S : Set ((Θ → ℝ) × ℝ) := {ω | s < ω.2}
  refine @MeasurableSpace.generateFrom_induction _
    ({A | ∃ r ≤ s, ∃ B : Set (Θ → ℝ), MeasurableSet B ∧ A = (fun ω => simplePath f ω r) ⁻¹' B} ∪
      {A | ∃ r ≤ s, A = {ω : (Θ → ℝ) × ℝ | ω.2 ≤ r}})
    (fun A _ => (S ⊆ A) ∨ Disjoint S A) ?_ ?_ ?_ ?_ A hA
  · rintro A (⟨r, hrs, B, -, rfl⟩ | ⟨r, hrs, rfl⟩) _
    · by_cases hmem : contBeliefN f r ∈ B
      · refine Or.inl fun ω hω => ?_
        have hrω : r < ω.2 := lt_of_le_of_lt hrs hω
        simpa [simplePath, hrω] using hmem
      · refine Or.inr (Set.disjoint_left.2 fun ω hω hωA => ?_)
        have hrω : r < ω.2 := lt_of_le_of_lt hrs hω
        exact hmem (by simpa [simplePath, hrω] using hωA)
    · refine Or.inr (Set.disjoint_left.2 fun ω hω hωA => ?_)
      exact not_lt.2 (hωA.trans hrs) hω
  · exact Or.inr (disjoint_empty S)
  · rintro A _ (hsub | hdisj)
    · exact Or.inr (Set.disjoint_left.2 fun ω hω hωc => hωc (hsub hω))
    · exact Or.inl fun ω hω hωA => (Set.disjoint_left.1 hdisj) hω hωA
  · rintro F _ hF
    by_cases hex : ∃ n, S ⊆ F n
    · rcases hex with ⟨n, hn⟩
      exact Or.inl fun ω hω => mem_iUnion.2 ⟨n, hn hω⟩
    · push Not at hex
      have hdisj : ∀ n, Disjoint S (F n) := fun n => (hF n).resolve_left (hex n)
      exact Or.inr (Set.disjoint_left.2 fun ω hω hωU => by
        rcases mem_iUnion.1 hωU with ⟨n, hn⟩
        exact (Set.disjoint_left.1 (hdisj n)) hω hn)

private lemma simpleFiltration_isFiltration {Θ : Type} [Fintype Θ]
    (f : Measure ((Θ → ℝ) × ℝ)) :
    IsFiltration (inferInstance : MeasurableSpace ((Θ → ℝ) × ℝ)) (simpleFiltration f) := by
  refine ⟨fun s t hst => MeasurableSpace.generateFrom_mono ?_, fun t => MeasurableSpace.generateFrom_le ?_⟩
  · rintro A (⟨r, hrs, B, hB, rfl⟩ | ⟨r, hrs, rfl⟩)
    · exact Or.inl ⟨r, hrs.trans hst, B, hB, rfl⟩
    · exact Or.inr ⟨r, hrs.trans hst, rfl⟩
  · rintro A (⟨r, _, B, hB, rfl⟩ | ⟨r, _, rfl⟩)
    · have hm : Measurable (fun ω : (Θ → ℝ) × ℝ => simplePath f ω r) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_fst
      exact hm hB
    · exact measurable_snd measurableSet_Iic

private lemma contBelief_setIntegral_eq {Θ : Type} [Fintype Θ] (M : Model Θ)
    {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) (r : ℝ) :
    ∫ ω in {ω : (Θ → ℝ) × ℝ | r < ω.2}, contBeliefN f r ∂f =
      ∫ ω in {ω : (Θ → ℝ) × ℝ | r < ω.2}, ω.1 ∂f := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  set S : Set ((Θ → ℝ) × ℝ) := {ω | r < ω.2}
  have hint_snd : Integrable (fun ω : (Θ → ℝ) × ℝ => ω.1) (f.restrict S) := by
    refine Integrable.of_bound continuous_fst.measurable.aestronglyMeasurable 1 ?_
    refine ae_restrict_of_ae (hfD.mono fun ω hω => ?_)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact feasible_bound_simplex _ hω.1
  have hint_fst : Integrable (fun _ : (Θ → ℝ) × ℝ => contBeliefN f r) (f.restrict S) :=
    integrable_const _
  ext θ
  have h1 : (∫ ω in S, contBeliefN f r ∂f) θ = ∫ ω in S, contBeliefN f r θ ∂f := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integral_comp_comm hint_fst
    simpa using this
  have h2 : (∫ ω in S, ω.1 ∂f) θ = ∫ ω in S, ω.1 θ ∂f := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integral_comp_comm hint_snd
    simpa using this.symm
  rw [h1, h2]
  by_cases hS0 : f S = 0
  · rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure, integral_zero_measure]
  · have hr_pos : 0 < f.real S := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hS0 (measure_ne_top f S)
    rw [setIntegral_const, smul_eq_mul]
    simp only [contBeliefN, Pi.smul_apply, smul_eq_mul, contBelief]
    rw [mul_inv_cancel_left₀ hr_pos.ne']

private lemma lemma_3_part2 {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (hocc : M.OCC f) :
    M.IsFeasible f (simpleFiltration f) (simpleProc f) ∧
      M.IsObedient f (simpleFiltration f) (simpleProc f) Prod.snd ∧
      outcome f (simpleProc f) Prod.snd = f := by
  have hprob : IsProbabilityMeasure f := hf.1
  have hfD : ∀ᵐ p ∂f, p ∈ M.D := ae_iff.2 hf.2.1
  have h_out : outcome f (simpleProc f) Prod.snd = f := by
    have heq : (fun ω : (Θ → ℝ) × ℝ => (simpleProc f ω.2 ω, ω.2)) = id := by
      ext ω <;> simp [simpleProc, simplePath]
    rw [outcome, heq, Measure.map_id]
  have h_cadlag : ∀ᵐ ω ∂f, (∀ t ∈ M.T, simpleProc f t ω ∈ stdSimplex ℝ Θ) ∧
      IsCadlagOn M.Tbar (fun t => simpleProc f t ω) :=
    simplePath_cadlag_simplex M hf
  have h_feas : M.IsFeasible f (simpleFiltration f) (simpleProc f) := by
    refine ⟨hprob, simpleFiltration_isFiltration f, h_cadlag, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨fun B hB => MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨t, le_rfl, B, hB, rfl⟩), ?_⟩
      have hm : Measurable (simpleProc f t) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_fst
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards [h_cadlag] with ω ⟨hsim, _⟩
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun θ => feasible_bound_simplex _ (hsim t ht) θ
    · intro s t hs0 hst htT
      have hsT : s ∈ M.T := ⟨hs0, hst.trans htT⟩
      have htT' : t ∈ M.T := ⟨hs0.trans hst, htT⟩
      have hs_int : Integrable (simpleProc f s) f := by
        have hm : Measurable (simpleProc f s) :=
          Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_fst
        refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
        filter_upwards [h_cadlag] with ω ⟨hsim, _⟩
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun θ => feasible_bound_simplex _ (hsim s hsT) θ
      have ht_int : Integrable (simpleProc f t) f := by
        have hm : Measurable (simpleProc f t) :=
          Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_fst
        refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
        filter_upwards [h_cadlag] with ω ⟨hsim, _⟩
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun θ => feasible_bound_simplex _ (hsim t htT') θ
      have hs_meas : Measurable[simpleFiltration f s] (simpleProc f s) :=
        fun B hB => MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨s, le_rfl, B, hB, rfl⟩)
      refine (ae_eq_condExp_of_forall_setIntegral_eq ((simpleFiltration_isFiltration f).2 s)
        ht_int (fun A _ _ => hs_int.integrableOn) (fun A hA _ => ?_)
        hs_meas.aestronglyMeasurable).symm
      let S_le : Set ((Θ → ℝ) × ℝ) := {ω | ω.2 ≤ s}
      let S_gt : Set ((Θ → ℝ) × ℝ) := {ω | s < ω.2}
      have hS_le_meas : MeasurableSet S_le := measurable_snd measurableSet_Iic
      have hS_gt_meas : MeasurableSet S_gt := measurableSet_lt measurable_const measurable_snd
      have hA_meas : MeasurableSet A := (simpleFiltration_isFiltration f).2 s A hA
      have hdisj : Disjoint (A ∩ S_le) (A ∩ S_gt) := by
        rw [Set.disjoint_left]; rintro ω ⟨_, (h1 : ω.2 ≤ s)⟩ ⟨_, (h2 : s < ω.2)⟩; exact not_le.2 h2 h1
      have hunion : A = (A ∩ S_le) ∪ (A ∩ S_gt) := by
        ext ω; simp only [mem_union, mem_inter_iff, Set.mem_setOf_eq, S_le, S_gt]
        by_cases h : ω.2 ≤ s <;> simp [h, not_le.1]
      rw [hunion, setIntegral_union hdisj (hA_meas.inter hS_gt_meas) hs_int.integrableOn hs_int.integrableOn,
        setIntegral_union hdisj (hA_meas.inter hS_gt_meas) ht_int.integrableOn ht_int.integrableOn]
      have h_le_eq : ∫ ω in A ∩ S_le, simpleProc f s ω ∂f = ∫ ω in A ∩ S_le, simpleProc f t ω ∂f := by
        refine setIntegral_congr_fun (hA_meas.inter hS_le_meas) fun ω hω => ?_
        have hns : ¬ s < ω.2 := not_lt.2 hω.2
        have hnt : ¬ t < ω.2 := not_lt.2 (hω.2.trans hst)
        simp [simpleProc, simplePath, hns, hnt]
      have h_gt_eq : ∫ ω in A ∩ S_gt, simpleProc f s ω ∂f = ∫ ω in A ∩ S_gt, simpleProc f t ω ∂f := by
        rcases simpleFiltration_atom f s hA with hsub | hdisjA
        · have heq_A : A ∩ S_gt = S_gt := inter_eq_right.2 hsub
          rw [heq_A]
          have h_lhs : ∫ ω in S_gt, simpleProc f s ω ∂f = ∫ ω in S_gt, ω.1 ∂f := by
            have heq1 : ∫ ω in S_gt, simpleProc f s ω ∂f = ∫ ω in S_gt, contBeliefN f s ∂f :=
              setIntegral_congr_fun hS_gt_meas fun ω hω => by
                dsimp [S_gt] at hω; simp [simpleProc, simplePath, hω]
            rw [heq1, contBelief_setIntegral_eq M hf s]
          let S_st : Set ((Θ → ℝ) × ℝ) := {ω | s < ω.2 ∧ ω.2 ≤ t}
          let S_t : Set ((Θ → ℝ) × ℝ) := {ω | t < ω.2}
          have hS_st_meas : MeasurableSet S_st := hS_gt_meas.inter (measurable_snd measurableSet_Iic)
          have hS_t_meas : MeasurableSet S_t := measurableSet_lt measurable_const measurable_snd
          have hdisj2 : Disjoint S_st S_t := by
            rw [Set.disjoint_left]; rintro ω ⟨_, h1⟩ h2; exact not_le.2 h2 h1
          have hunion2 : S_gt = S_st ∪ S_t := by
            ext ω; simp only [mem_union, Set.mem_setOf_eq, S_gt, S_st, S_t]
            by_cases h : ω.2 ≤ t <;> constructor <;> intro hω
            · exact Or.inl ⟨hω, h⟩
            · rcases hω with ⟨h1, _⟩ | h2; exact h1; exact hst.trans_lt h2
            · exact Or.inr (not_le.1 h)
            · rcases hω with ⟨h1, _⟩ | h2; exact h1; exact hst.trans_lt h2
          have hω1_int : Integrable (fun ω : (Θ → ℝ) × ℝ => ω.1) f := by
            refine Integrable.of_bound continuous_fst.measurable.aestronglyMeasurable 1 ?_
            exact hfD.mono fun ω hω => (pi_norm_le_iff_of_nonneg zero_le_one).2
              (feasible_bound_simplex _ hω.1)
          have h_rhs : ∫ ω in S_gt, simpleProc f t ω ∂f = ∫ ω in S_gt, ω.1 ∂f := by
            rw [hunion2, setIntegral_union hdisj2 hS_t_meas ht_int.integrableOn ht_int.integrableOn,
              setIntegral_union hdisj2 hS_t_meas hω1_int.integrableOn hω1_int.integrableOn]
            have h1 : ∫ ω in S_st, simpleProc f t ω ∂f = ∫ ω in S_st, ω.1 ∂f := by
              refine setIntegral_congr_fun hS_st_meas fun ω hω => ?_
              simp [simpleProc, simplePath, not_lt.2 hω.2]
            have h2 : ∫ ω in S_t, simpleProc f t ω ∂f = ∫ ω in S_t, ω.1 ∂f := by
              have heq2 : ∫ ω in S_t, simpleProc f t ω ∂f = ∫ ω in S_t, contBeliefN f t ∂f :=
                setIntegral_congr_fun hS_t_meas fun ω hω => by
                  dsimp [S_t] at hω; simp [simpleProc, simplePath, hω]
              rw [heq2, contBelief_setIntegral_eq M hf t]
            rw [h1, h2]
          rw [h_lhs, h_rhs]
        · have hemp : A ∩ S_gt = ∅ := disjoint_iff_inter_eq_empty.1 hdisjA.symm
          simp [hemp]
      rw [h_le_eq, h_gt_eq]
    · -- Initial condition ∫ simpleProc f 0 = M.μ0
      have h0T : (0 : ℝ) ∈ M.T := ⟨le_rfl, hM.Tbar_pos.le⟩
      have h0_int : Integrable (simpleProc f 0) f := by
        have hm : Measurable (simpleProc f 0) :=
          Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_fst
        refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
        filter_upwards [h_cadlag] with ω ⟨hsim, _⟩
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun θ => feasible_bound_simplex _ (hsim 0 h0T) θ
      have hω1_int : Integrable (fun ω : (Θ → ℝ) × ℝ => ω.1) f := by
        refine Integrable.of_bound continuous_fst.measurable.aestronglyMeasurable 1 ?_
        exact hfD.mono fun ω hω => (pi_norm_le_iff_of_nonneg zero_le_one).2
          (feasible_bound_simplex _ hω.1)
      let S_le0 : Set ((Θ → ℝ) × ℝ) := {ω | ω.2 ≤ 0}
      let S_gt0 : Set ((Θ → ℝ) × ℝ) := {ω | 0 < ω.2}
      have hS_le0 : MeasurableSet S_le0 := measurable_snd measurableSet_Iic
      have hS_gt0 : MeasurableSet S_gt0 := measurableSet_lt measurable_const measurable_snd
      have hdisj : Disjoint S_le0 S_gt0 := by
        rw [Set.disjoint_left]; rintro ω (h1 : ω.2 ≤ 0) (h2 : 0 < ω.2); exact not_le.2 h2 h1
      have hunion : (univ : Set ((Θ → ℝ) × ℝ)) = S_le0 ∪ S_gt0 := by
        ext ω; simp only [mem_univ, mem_union, Set.mem_setOf_eq, S_le0, S_gt0, true_iff]; exact le_or_gt _ _
      have heq : ∫ ω, simpleProc f 0 ω ∂f = ∫ ω, ω.1 ∂f := by
        have h_lhs : ∫ ω, simpleProc f 0 ω ∂f =
            (∫ ω in S_le0, simpleProc f 0 ω ∂f) + ∫ ω in S_gt0, simpleProc f 0 ω ∂f := by
          rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt0 h0_int.integrableOn h0_int.integrableOn]
        have h_rhs : ∫ ω, ω.1 ∂f =
            (∫ ω in S_le0, ω.1 ∂f) + ∫ ω in S_gt0, ω.1 ∂f := by
          rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt0 hω1_int.integrableOn hω1_int.integrableOn]
        rw [h_lhs, h_rhs]
        have h1 : ∫ ω in S_le0, simpleProc f 0 ω ∂f = ∫ ω in S_le0, ω.1 ∂f := by
          refine setIntegral_congr_fun hS_le0 fun ω hω => by
            dsimp [S_le0] at hω; simp [simpleProc, simplePath, not_lt.2 hω]
        have h2 : ∫ ω in S_gt0, simpleProc f 0 ω ∂f = ∫ ω in S_gt0, ω.1 ∂f := by
          have heq2 : ∫ ω in S_gt0, simpleProc f 0 ω ∂f = ∫ ω in S_gt0, contBeliefN f 0 ∂f :=
            setIntegral_congr_fun hS_gt0 fun ω hω => by
              dsimp [S_gt0] at hω; simp [simpleProc, simplePath, hω]
          rw [heq2, contBelief_setIntegral_eq M hf 0]
        rw [h1, h2]
      ext θ
      rw [heq]
      have hproj : (∫ ω, ω.1 ∂f) θ = ∫ ω, ω.1 θ ∂f := by
        have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Θ => ℝ) θ).integral_comp_comm hω1_int
        simpa using this.symm
      rw [hproj, hf.2.2 θ]
  -- Obedience
  have h_obed : M.IsObedient f (simpleFiltration f) (simpleProc f) Prod.snd := by
    refine ⟨⟨hfD.mono fun _ h => h.2, fun t =>
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨t, le_rfl, rfl⟩)⟩, fun τ' hτ' => ?_⟩
    have hτ'_T : ∀ᵐ ω ∂f, τ' ω ∈ M.T := hτ'.1
    have hτ'_meas : Measurable τ' :=
      measurable_of_Iic fun t => (simpleFiltration_isFiltration f).2 t _ (hτ'.2 t)
    obtain ⟨CU, hCU⟩ := hM.U_bdd
    have hU_rhs_eq : M.stopValueU f (simpleProc f) Prod.snd = ∫ ω, M.U ω.1 ω.2 ∂f := by
      dsimp [Model.stopValueU]
      congr 1; ext ω; simp [simpleProc, simplePath]
    have hU_rhs_int : Integrable (fun ω : (Θ → ℝ) × ℝ => M.U ω.1 ω.2) f := by
      refine Integrable.of_bound hM.U_meas.aestronglyMeasurable CU ?_
      exact hfD.mono fun ω hω => hCU ω hω
    let E : Set ℝ := {t ∈ M.Tint | {ω : (Θ → ℝ) × ℝ | t < ω.2} ⊆ {ω | τ' ω ≤ t}}
    have hE_disj : ∀ t ∈ M.Tint, t ∉ E → ∀ ω : (Θ → ℝ) × ℝ, t < ω.2 → t < τ' ω := by
      intro t ht htE ω hω
      have hnot_sub : ¬ ({ω' : (Θ → ℝ) × ℝ | t < ω'.2} ⊆ {ω' | τ' ω' ≤ t}) :=
        fun h => htE ⟨ht, h⟩
      have hdisj := (simpleFiltration_atom f t (hτ'.2 t)).resolve_left hnot_sub
      exact not_le.1 fun hle => (Set.disjoint_left.1 hdisj) hω hle
    by_cases hE_ne : E.Nonempty
    · -- Case 2: E.Nonempty, let t* = sInf E
      set tstar : ℝ := sInf E
      have hE_bdd : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
      have htstar_mem : tstar ∈ M.Tint := by
        have hE' := hE_ne
        obtain ⟨t₀, ht₀⟩ := hE'
        exact ⟨le_csInf hE_ne fun t ht => ht.1.1, (csInf_le hE_bdd ht₀).trans_lt ht₀.1.2⟩
      have htstar_T : tstar ∈ M.T := ⟨htstar_mem.1, htstar_mem.2.le⟩
      have h_le_tstar : ∀ ω : (Θ → ℝ) × ℝ, τ' ω ∈ M.T → ω.2 ≤ tstar → ω.2 ≤ τ' ω := by
        intro ω hωτ hω_le
        by_contra hlt
        have hτlt : τ' ω < ω.2 := not_le.1 hlt
        let s := (τ' ω + ω.2) / 2
        have hs_mem : s ∈ M.Tint :=
          ⟨by dsimp [s]; linarith [hωτ.1, hτlt], by dsimp [s]; linarith [hω_le, htstar_mem.2, hτlt]⟩
        have hs_lt_tstar : s < tstar := by dsimp [s]; linarith
        have hs_notE : s ∉ E := fun hsE => not_lt.2 (csInf_le hE_bdd hsE) hs_lt_tstar
        have hlt' := hE_disj s hs_mem hs_notE ω (by dsimp [s]; linarith)
        dsimp [s] at hlt'; linarith
      have h_gt_tstar : ∀ ω : (Θ → ℝ) × ℝ, τ' ω ∈ M.T → tstar < ω.2 → τ' ω = tstar := by
        intro ω hωτ hω_gt
        have h1 : tstar ≤ τ' ω := by
          by_contra hlt
          have hτlt : τ' ω < tstar := not_le.1 hlt
          let s := (τ' ω + tstar) / 2
          have hs_mem : s ∈ M.Tint :=
            ⟨by dsimp [s]; linarith [hωτ.1, htstar_mem.1], by dsimp [s]; linarith [htstar_mem.2, hτlt]⟩
          have hs_notE : s ∉ E := fun hsE => not_lt.2 (csInf_le hE_bdd hsE) (by dsimp [s]; linarith)
          have hlt' := hE_disj s hs_mem hs_notE ω (by dsimp [s]; linarith)
          dsimp [s] at hlt'; linarith
        have h2 : τ' ω ≤ tstar := by
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨t₁, ht₁E, ht₁_lt⟩ := (csInf_lt_iff hE_bdd hE_ne).1
            (lt_min (lt_add_of_pos_right tstar hε) hω_gt)
          have ht₁_lt_ω : t₁ < ω.2 := ht₁_lt.trans_le (min_le_right _ _)
          have hτ_le_t₁ : τ' ω ≤ t₁ := ht₁E.2 ht₁_lt_ω
          exact hτ_le_t₁.trans_lt (ht₁_lt.trans_le (min_le_left _ _))
        exact le_antisymm h2 h1
      let S_le : Set ((Θ → ℝ) × ℝ) := {ω | ω.2 ≤ tstar}
      let S_gt : Set ((Θ → ℝ) × ℝ) := {ω | tstar < ω.2}
      have hS_le : MeasurableSet S_le := measurable_snd measurableSet_Iic
      have hS_gt : MeasurableSet S_gt := measurableSet_lt measurable_const measurable_snd
      have hdisj : Disjoint S_le S_gt := by
        rw [Set.disjoint_left]; rintro ω (h1 : ω.2 ≤ tstar) (h2 : tstar < ω.2); exact not_le.2 h2 h1
      have hunion : (univ : Set ((Θ → ℝ) × ℝ)) = S_le ∪ S_gt := by
        ext ω; simp only [mem_univ, mem_union, Set.mem_setOf_eq, S_le, S_gt, true_iff]; exact le_or_gt _ _
      have h_ae_eq : ∀ᵐ ω ∂f, M.U (simpleProc f (τ' ω) ω) (τ' ω) =
          if ω.2 ≤ tstar then M.U ω.1 (τ' ω) else M.U (contBeliefN f tstar) tstar := by
        filter_upwards [hτ'_T] with ω hωτ
        by_cases hle : ω.2 ≤ tstar
        · rw [if_pos hle]
          have hωτ_ge := h_le_tstar ω hωτ hle
          simp [simpleProc, simplePath, not_lt.2 hωτ_ge]
        · rw [if_neg hle]
          have hτ_eq := h_gt_tstar ω hωτ (not_le.1 hle)
          rw [hτ_eq]
          simp [simpleProc, simplePath, not_le.1 hle]
      have h_lhs_int : Integrable (fun ω => M.U (simpleProc f (τ' ω) ω) (τ' ω)) f := by
        have hm : Measurable (fun ω : (Θ → ℝ) × ℝ =>
            if ω.2 ≤ tstar then M.U ω.1 (τ' ω) else M.U (contBeliefN f tstar) tstar) :=
          Measurable.ite hS_le (hM.U_meas.comp (measurable_fst.prodMk hτ'_meas)) measurable_const
        have hae_m : AEStronglyMeasurable (fun ω => M.U (simpleProc f (τ' ω) ω) (τ' ω)) f :=
          hm.aestronglyMeasurable.congr (h_ae_eq.mono fun _ h => h.symm)
        refine Integrable.of_bound hae_m (max CU |M.U (contBeliefN f tstar) tstar|) ?_
        filter_upwards [h_ae_eq, hfD, hτ'_T] with ω hω hωD hωτ
        rw [hω]
        by_cases hle : ω.2 ≤ tstar
        · rw [if_pos hle]
          exact le_max_of_le_left (hCU (ω.1, τ' ω) ⟨hωD.1, hωτ⟩)
        · rw [if_neg hle]
          exact le_max_right _ _
      rw [Model.stopValueU, hU_rhs_eq, integral_congr_ae h_ae_eq]
      have h_if_int : Integrable (fun ω : (Θ → ℝ) × ℝ =>
          if ω.2 ≤ tstar then M.U ω.1 (τ' ω) else M.U (contBeliefN f tstar) tstar) f :=
        h_lhs_int.congr h_ae_eq
      have h_split_l : ∫ ω, (if ω.2 ≤ tstar then M.U ω.1 (τ' ω) else M.U (contBeliefN f tstar) tstar) ∂f =
          (∫ ω in S_le, if ω.2 ≤ tstar then M.U ω.1 (τ' ω) else M.U (contBeliefN f tstar) tstar ∂f) +
          ∫ ω in S_gt, if ω.2 ≤ tstar then M.U ω.1 (τ' ω) else M.U (contBeliefN f tstar) tstar ∂f := by
        rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt h_if_int.integrableOn h_if_int.integrableOn]
      have h_split_r : ∫ ω, M.U ω.1 ω.2 ∂f =
          (∫ ω in S_le, M.U ω.1 ω.2 ∂f) + ∫ ω in S_gt, M.U ω.1 ω.2 ∂f := by
        rw [← setIntegral_univ, hunion, setIntegral_union hdisj hS_gt hU_rhs_int.integrableOn hU_rhs_int.integrableOn]
      rw [h_split_l, h_split_r]
      refine add_le_add ?_ ?_
      · refine setIntegral_mono_ae_restrict h_if_int.integrableOn hU_rhs_int.integrableOn ?_
        filter_upwards [ae_restrict_of_ae (hfD.and hτ'_T), ae_restrict_mem hS_le] with ω ⟨hωD, hωτ⟩ hle
        dsimp [S_le] at hle
        rw [if_pos hle]
        exact hM.U_antitone ω.1 hωD.1 hωD.2 hωτ (h_le_tstar ω hωτ hle)
      · have h_gt_lhs : ∫ ω in S_gt,
            (if ω.2 ≤ tstar then M.U ω.1 (τ' ω) else M.U (contBeliefN f tstar) tstar) ∂f =
            ∫ _ω in S_gt, M.U (contBeliefN f tstar) tstar ∂f :=
          setIntegral_congr_fun hS_gt fun ω (hω : tstar < ω.2) => if_neg (not_le.2 hω)
        rw [h_gt_lhs]
        by_cases hS0 : f S_gt = 0
        · rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure, integral_zero_measure]
        · have hr_pos : 0 < f.real S_gt := by
            rw [measureReal_def]; exact ENNReal.toReal_pos hS0 (measure_ne_top f S_gt)
          have hsum_cb : ∑ θ, contBelief f tstar θ = f.real S_gt := by
            have hintθ : ∀ θ, Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) (f.restrict S_gt) := fun θ =>
              Integrable.of_bound ((continuous_apply θ).comp continuous_fst).measurable.aestronglyMeasurable 1
                (ae_restrict_of_ae (hfD.mono fun p hp => (Real.norm_of_nonneg (hp.1.1 θ)).trans_le
                  ((Finset.single_le_sum (fun θ' _ => hp.1.1 θ') (Finset.mem_univ θ)).trans hp.1.2.le)))
            dsimp [contBelief]
            rw [← integral_finsetSum _ fun θ _ => hintθ θ]
            have hcongr : ∫ p in S_gt, (∑ θ, p.1 θ) ∂f = ∫ _p in S_gt, (1 : ℝ) ∂f :=
              integral_congr_ae (ae_restrict_of_ae (hfD.mono fun p hp => hp.1.2))
            rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
          have hUhom_eq : M.Uhom (contBelief f tstar) tstar = f.real S_gt * M.U (contBeliefN f tstar) tstar := by
            dsimp [Model.Uhom, contBeliefN]
            rw [hsum_cb, if_neg hr_pos.ne']
          have hocc_t : 0 ≤ M.slack f tstar := hocc tstar htstar_mem
          have h_cv : M.Uhom (contBelief f tstar) tstar ≤ M.contValue f tstar := by
            dsimp [Model.slack] at hocc_t; linarith
          rw [setIntegral_const, smul_eq_mul, ← hUhom_eq]
          exact h_cv
    · -- Case 1: E = ∅ → ∀ᵐ ω, ω.2 ≤ τ' ω
      have h_ae_ge : ∀ᵐ ω ∂f, ω.2 ≤ τ' ω := by
        filter_upwards [hτ'_T, hfD] with ω hωτ hωD
        by_contra hlt
        have hτlt : τ' ω < ω.2 := not_le.1 hlt
        have hτ_mem : τ' ω ∈ M.Tint := ⟨hωτ.1, hτlt.trans_le hωD.2.2⟩
        have hnotE : τ' ω ∉ E := fun h => hE_ne ⟨_, h⟩
        exact lt_irrefl (τ' ω) (hE_disj (τ' ω) hτ_mem hnotE ω hτlt)
      have h_lhs_int : Integrable (fun ω => M.U (simpleProc f (τ' ω) ω) (τ' ω)) f := by
        have h_ae_eq : ∀ᵐ ω ∂f, M.U (simpleProc f (τ' ω) ω) (τ' ω) = M.U ω.1 (τ' ω) :=
          h_ae_ge.mono fun ω hle => by simp [simpleProc, simplePath, not_lt.2 hle]
        have hm : Measurable (fun ω : (Θ → ℝ) × ℝ => M.U ω.1 (τ' ω)) :=
          hM.U_meas.comp (measurable_fst.prodMk hτ'_meas)
        refine Integrable.of_bound (hm.aestronglyMeasurable.congr (h_ae_eq.mono fun _ h => h.symm)) CU ?_
        filter_upwards [h_ae_eq, hfD, hτ'_T] with ω hω hωD hωτ
        rw [hω]; exact hCU (ω.1, τ' ω) ⟨hωD.1, hωτ⟩
      rw [Model.stopValueU, hU_rhs_eq]
      refine integral_mono_ae h_lhs_int hU_rhs_int ?_
      filter_upwards [h_ae_ge, hfD, hτ'_T] with ω hle hωD hωτ
      have hsp : simpleProc f (τ' ω) ω = ω.1 := by simp [simpleProc, simplePath, not_lt.2 hle]
      rw [hsp]
      exact hM.U_antitone ω.1 hωD.1 hωD.2 hωτ hle
  exact ⟨h_feas, h_obed, h_out⟩

theorem solution {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) :
    (∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : ℝ → MeasurableSpace Ω)
      (μ : ℝ → Ω → (Θ → ℝ)) (τ : Ω → ℝ),
      M.IsFeasible P ℱ μ → M.IsObedient P ℱ μ τ →
        M.InDeltaMu0 (outcome P μ τ) ∧ M.OCC (outcome P μ τ)) ∧
    ∀ f : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f → M.OCC f →
      M.IsFeasible f (simpleFiltration f) (simpleProc f) ∧
        M.IsObedient f (simpleFiltration f) (simpleProc f) Prod.snd ∧
        outcome f (simpleProc f) Prod.snd = f :=
  ⟨fun _ _ P ℱ μ τ hfeas hobed => lemma_3_part1 M hM P ℱ μ τ hfeas hobed,
   fun f hf hocc => lemma_3_part2 M hM f hf hocc⟩
