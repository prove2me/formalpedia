-- Prove2me | solution 1 for MultiunitProphetEVT.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:18:33.816848+00:00
-- url     : https://prove2.me/submissions/1c8a1531-dd04-47ef-b86e-29977256da9f

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue

namespace MultiunitProphetEVT
end MultiunitProphetEVT

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Set Filter

/-- Tail-integral identity `E[(X - c)⁺] = ∫_c^∞ F̄`. -/
private lemma posPart_integral_eq_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (c : ℝ) :
    ∫ x, max (x - c) 0 ∂μ = ∫ u in Ioi c, tailF μ u := by
  have hint : Integrable (fun x : ℝ => max (x - c) 0) μ :=
    (hmean.sub (integrable_const c)).pos_part
  rw [hint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun x => le_max_right _ _)]
  have hset : ∀ t : ℝ, 0 < t → {a : ℝ | t < max (a - c) 0} = Ioi (t + c) := by
    intro t ht
    ext a
    simp only [mem_ofPred_eq, mem_Ioi]
    constructor
    · intro h
      rcases le_total (a - c) 0 with h' | h'
      · rw [max_eq_right h'] at h; linarith
      · rw [max_eq_left h'] at h; linarith
    · intro h
      rw [max_eq_left (by linarith)]; linarith
  have h1 : ∫ t in Ioi (0 : ℝ), μ.real {a : ℝ | t < max (a - c) 0} =
      ∫ t in Ioi (0 : ℝ), tailF μ (t + c) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [hset t ht, tailF, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic,
      probReal_univ]
  rw [h1]
  have h2 := (measurePreserving_add_right (volume : Measure ℝ) c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) (fun u => tailF μ u) (Ioi c)
  have h3 : (fun x : ℝ => x + c) ⁻¹' Ioi c = Ioi 0 := by
    ext x; simp
  rw [h3] at h2
  exact h2

/-- For a continuous distribution function and `p ∈ (0,1)`, `F(F←(p)) = p`. -/
private lemma cdf_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    cdf μ (ResAllocGaps.quantile μ p) = p := by
  set S := {v : ℝ | p ≤ cdf μ v} with hS
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨v, hv.le⟩
  have hbdd : BddBelow S := by
    obtain ⟨v0, hv0⟩ := Filter.eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0))
    refine ⟨v0, fun v hv => ?_⟩
    by_contra h
    push Not at h
    have := hv0 v h.le
    simp only [hS, mem_ofPred_eq] at hv
    linarith
  have hclosed : IsClosed S := isClosed_le continuous_const hcont
  have hmem : ResAllocGaps.quantile μ p ∈ S := hclosed.csInf_mem hne hbdd
  apply le_antisymm _ hmem
  by_contra h
  push Not at h
  set q := ResAllocGaps.quantile μ p
  have hev : ∀ᶠ v in nhdsWithin q (Iio q), p < cdf μ v :=
    ((hcont.continuousAt (x := q)).tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h)
  obtain ⟨v, hv1, hv2⟩ := (hev.and self_mem_nhdsWithin).exists
  have : q ≤ v := csInf_le hbdd hv1.le
  exact absurd hv2 (not_lt.mpr this)

/-- No atoms: `μ {q} = 0`. -/
private lemma singleton_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (q : ℝ) : μ {q} = 0 := by
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton]
  have hl : Function.leftLim (cdf μ) q = cdf μ q :=
    ((cdf μ).mono.continuousWithinAt_Iio_iff_leftLim_eq).mp hcont.continuousAt.continuousWithinAt
  rw [hl, sub_self, ENNReal.ofReal_zero]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (n k : ℕ) (hn : 1 < n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ceVal μ n k =
      (k : ℝ) / n * ceVal μ (n - 1) (k - 1) +
        (∫ u in Ioi (if k < n then ResAllocGaps.quantile μ (1 - (k : ℝ) / n) else 0), tailF μ u) +
        (if k < n then ResAllocGaps.quantile μ (1 - (k : ℝ) / n) else 0) * ((k : ℝ) / n) +
        (1 - (k : ℝ) / n) * ceVal μ (n - 1) k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [ceVal]
  by_cases hlt : j + 1 < t + 1
  · simp only [if_pos hlt]
    set p : ℝ := 1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) with hp
    set q := ResAllocGaps.quantile μ p with hq
    have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    have hp0 : 0 < p := by
      rw [hp, sub_pos, div_lt_one hpos]; exact_mod_cast hlt
    have hp1 : p < 1 := by
      rw [hp, sub_lt_self_iff]; positivity
    have hFq : cdf μ q = p := cdf_quantile μ hcont p hp0 hp1
    have hq0 : μ {q} = 0 := singleton_zero μ hcont q
    have hIio : μ.real (Iio q) = p := by
      rw [← hFq, cdf_eq_real]
      exact measureReal_congr (Iio_ae_eq_Iic' hq0)
    have hIci : μ.real (Ici q) = 1 - p := by
      rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ, hIio]
    have hint : ∫ x in Ici q, x ∂μ = q * (1 - p) + ∫ u in Ioi q, tailF μ u := by
      rw [← posPart_integral_eq_tail μ hmean q]
      have h1 : ∫ x in Ici q, (x - q) ∂μ = ∫ x, max (x - q) 0 ∂μ := by
        rw [← integral_indicator measurableSet_Ici]
        congr 1
        funext x
        by_cases hx : x ∈ Ici q
        · rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr hx)]
        · rw [indicator_of_notMem hx]
          simp only [mem_Ici, not_le] at hx
          rw [max_eq_right (by linarith)]
      rw [← h1, integral_sub hmean.integrableOn (integrable_const _).integrableOn,
        setIntegral_const, hIci, smul_eq_mul]
      ring
    rw [hint, hIci, hIio]
    have : (1 : ℝ) - p = ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by rw [hp]; ring
    rw [this]
    ring
  · simp only [if_neg hlt]
    have hjt : j = t := by omega
    subst hjt
    have hone : ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 := div_self (by positivity)
    rw [hone, ← posPart_integral_eq_tail μ hmean 0]
    have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
      rw [ae_iff]
      have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
      rw [this]; exact hμ
    have h1 : ∫ x, max (x - 0) 0 ∂μ = ∫ x, x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      simp [max_eq_left hx]
    rw [h1]
    ring
