-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_bounded_of_frozen_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:12:15.936722+00:00
-- url     : https://prove2.me/submissions/59c4444f-6dbe-4698-8e11-54fb43bf3ebf

import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma fb_ber_meas (θ : ℝ) (hθ : 0 < θ ∧ θ < 1) :
    let μ : Measure ℝ := ENNReal.ofReal (1 - θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal θ • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ Integrable id μ ∧ ∫ t, t ∂μ = θ := by
  intro μ
  have hi : ∀ (a : ℝ) (r : ℝ≥0∞), r ≠ ⊤ → Integrable (fun t : ℝ => t) (r • Measure.dirac a) := fun a r hr =>
    (integrable_dirac (by simp)).smul_measure hr
  refine ⟨⟨?_⟩, (hi 0 _ ENNReal.ofReal_ne_top).add_measure (hi 1 _ ENNReal.ofReal_ne_top), ?_⟩
  · simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1.le]
    simp
  · simp only [μ]
    rw [integral_add_measure (hi 0 _ ENNReal.ofReal_ne_top) (hi 1 _ ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith [hθ.2]), ENNReal.toReal_ofReal hθ.1.le]
    simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (s z : Fin M) (μs : ℝ) (hμs : 0 < μs ∧ μs < 1)
    (p : ℝ) (hp : 0 < p ∧ p < 1) (K : ℕ)
    (hNz : ∀ᶠ n in atTop, N n z = K) (hθz : ∀ᶠ n in atTop, θ n z = p)
    (hθsl : Tendsto (fun n => θ n s) atTop (𝓝 μs)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop, gammaRate Fam (N n) (θ n) s z ≤ C := by
  set κ : ℝ → ℝ := fun v => v * Real.log (v / p) + (1 - v) * Real.log ((1 - v) / (1 - p)) with hκ
  have hc : ContinuousAt κ μs := by
    have h1 : ContinuousAt (fun v : ℝ => v / p) μs := continuousAt_id.div_const p
    have h2 : ContinuousAt (fun v : ℝ => (1 - v) / (1 - p)) μs :=
      (continuousAt_const.sub continuousAt_id).div_const _
    exact (continuousAt_id.mul (h1.log (div_ne_zero hμs.1.ne' hp.1.ne'))).add
      ((continuousAt_const.sub continuousAt_id).mul (h2.log (div_ne_zero
        (show (1 : ℝ) - μs ≠ 0 by linarith [hμs.2]) (show (1 : ℝ) - p ≠ 0 by linarith [hp.2]))))
  refine ⟨ENNReal.ofReal ((K : ℝ) * (κ μs + 1)), ENNReal.ofReal_ne_top, ?_⟩
  have e1 : ∀ᶠ n in atTop, κ (θ n s) < κ μs + 1 :=
    (hc.tendsto.comp hθsl) (Iio_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in atTop, θ n s ∈ Ioo 0 1 := hθsl (Ioo_mem_nhds hμs.1 hμs.2)
  filter_upwards [hNz, hθz, e1, e2] with n hN hθ h1 h2
  have hs : 0 < θ n s ∧ θ n s < 1 := ⟨h2.1, h2.2⟩
  have hz : 0 < θ n z ∧ θ n z < 1 := by rw [hθ]; exact hp
  have hF : ∀ z, 0 < θ n z ∧ θ n z < 1 → Fam z (θ n z) =
      ENNReal.ofReal (1 - θ n z) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (θ n z) • Measure.dirac (1 : ℝ) := by
    intro z hz
    rw [hFam, min_eq_right hz.2.le, max_eq_right hz.1.le]
  have hdom : ∀ z (u t : ℝ), (0 < u ∧ u < 1) → (0 < t ∧ t < 1) → (u, t) ∈ effDom Fam z := by
    intro z u t hu ht
    unfold effDom
    have hopen : IsOpen {p : ℝ × ℝ | (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1)} :=
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    refine interior_maximal ?_ hopen ⟨hu, ht⟩
    intro p hp
    simp only [Set.mem_ofPred_eq]
    rw [rateI_bernoulli Fam hFam z p.1 p.2 hp.1 hp.2]
    exact EReal.coe_ne_top _
  have hmem : ∀ u ∈ uIcc (θ n s) (θ n z), 0 < u ∧ u < 1 := by
    intro u hu
    rcases le_total (θ n s) (θ n z) with h | h
    · rw [uIcc_of_le h] at hu
      exact ⟨lt_of_lt_of_le hs.1 hu.1, lt_of_le_of_lt hu.2 hz.2⟩
    · rw [uIcc_of_ge h] at hu
      exact ⟨lt_of_lt_of_le hz.1 hu.1, lt_of_le_of_lt hu.2 hs.2⟩
  obtain ⟨px, ix, mx⟩ := fb_ber_meas (θ n s) hs
  obtain ⟨py, iy, my⟩ := fb_ber_meas (θ n z) hz
  rw [← hF s hs] at px ix mx
  rw [← hF z hz] at py iy my
  have hle := gammaRate_le_of_mem_uIcc Fam (N n) (θ n) s z px ix mx py iy my
    (fun u hu => hdom s u _ (hmem u hu) hs) (fun u hu => hdom z u _ (hmem u hu) hz)
    (θ n s) left_mem_uIcc
  have r1 : rateE Fam s (θ n s) (θ n s) = 0 := by
    unfold rateE
    rw [rateI_bernoulli Fam hFam s _ _ hs hs, div_self hs.1.ne',
      div_self (show (1 : ℝ) - θ n s ≠ 0 by linarith [hs.2]), Real.log_one]
    simp
  have r2 : rateE Fam z (θ n s) (θ n z) = ENNReal.ofReal (κ (θ n s)) := by
    unfold rateE
    rw [rateI_bernoulli Fam hFam z _ _ hs hz, hθ]
    exact EReal.real_coe_toENNReal _
  rw [r1, r2, mul_zero, zero_add, hN] at hle
  refine hle.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _))


