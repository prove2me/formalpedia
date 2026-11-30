-- Prove2me | solution 1 for FoundationsML.MultiClass.surrogate_consistency_implies_error_in_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:44:09.929907+00:00
-- url     : https://prove2.me/submissions/b14819f8-ac36-4325-8a42-64e8f442b4cb

import Mathlib
open MeasureTheory Filter Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e D : ℕ → Ω → ℝ) (he0 : ∀ n ω, 0 ≤ e n ω) (hD0 : ∀ n ω, 0 ≤ D n ω)
    (hDint : ∀ n, Integrable (D n) μ)
    (hED : Tendsto (fun n => ∫ ω, D n ω ∂μ) atTop (𝓝 0))
    (hcal : ∀ ε > 0, ∃ δ > 0, ∀ n ω, D n ω < δ → e n ω < ε) :
    TendstoInMeasure μ e atTop (fun _ => 0) := by
  intro ε hε
  rcases eq_or_ne ε ⊤ with htop | hne
  · subst htop
    have : ∀ n, {x | (⊤ : ENNReal) ≤ edist (e n x) 0} = ∅ := by
      intro n; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, top_le_iff]
      exact edist_ne_top _ _
    simp only [this, measure_empty]
    exact tendsto_const_nhds
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hne
  obtain ⟨δ, hδ, hcalδ⟩ := hcal _ hεr
  have hsub : ∀ n, {x | ε ≤ edist (e n x) 0} ⊆ {x | δ ≤ D n x} := by
    intro n x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_contra hlt
    push Not at hlt
    have h1 := hcalδ n x hlt
    have h2 : edist (e n x) 0 = ENNReal.ofReal (e n x) := by
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (he0 n x)]
    rw [h2] at hx
    have := (ENNReal.le_ofReal_iff_toReal_le hne (he0 n x)).1 hx
    linarith
  have hmk : ∀ n, μ {x | δ ≤ D n x} ≤ ENNReal.ofReal ((∫ ω, D n ω ∂μ) / δ) := by
    intro n
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hD0 n)) (hDint n) δ
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hδ]
    simpa [measureReal_def, mul_comm] using hm
  have hlim : Tendsto (fun n => ENNReal.ofReal ((∫ ω, D n ω ∂μ) / δ)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hED.div_const δ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => bot_le) (fun n => (measure_mono (hsub n)).trans (hmk n))
