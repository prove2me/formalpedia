-- Prove2me | solution 1 for LefebvreVariations.azuma_hoeffding_single_step
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T01:14:56.390862+00:00
-- url     : https://prove2.me/submissions/1d6fb34e-8447-475e-9154-515e0d4927ea

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace AzW

lemma one_side {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (a b m lam : ℝ)
    (hb : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc a b) (hm : ∫ ω, Y ω ∂P ≤ m) (hl : 0 < lam) :
    P {ω | m + lam ≤ Y ω} ≤ ENNReal.ofReal (Real.exp (-2 * lam ^ 2 / (b - a) ^ 2)) := by
  have H := hasSubgaussianMGF_of_mem_Icc hY hb
  have hc := H.measure_ge_le hl.le
  have hsub : {ω | m + lam ≤ Y ω} ⊆ {ω | lam ≤ Y ω - ∫ ω, Y ω ∂P} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    linarith
  have hexp : -lam ^ 2 / (2 * (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ)) = -2 * lam ^ 2 / (b - a) ^ 2 := by
    have : (2 * (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ)) = (b - a) ^ 2 / 2 := by
      push_cast
      rw [Real.norm_eq_abs, div_pow, sq_abs]
      ring
    rw [this, div_div_eq_mul_div]
    ring
  rw [hexp] at hc
  calc P {ω | m + lam ≤ Y ω} ≤ P {ω | lam ≤ Y ω - ∫ ω, Y ω ∂P} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | lam ≤ Y ω - ∫ ω, Y ω ∂P}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-2 * lam ^ 2 / (b - a) ^ 2)) := ENNReal.ofReal_le_ofReal hc

end AzW

open AzW in
theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (n : ℕ) (hn : n = 1) (a b μ : ℕ → ℝ)
    (hab : ∀ t ∈ Finset.Icc 1 n, ∀ᵐ ω ∂P, a t ≤ X t ω ∧ X t ω ≤ b t) :
    ((∀ t ∈ Finset.Icc 1 n, P[X t | ℱ (t - 1)] ≤ᵐ[P] fun _ => μ t) →
      ∀ lam : ℝ, 0 < lam →
        P {ω | ∑ t ∈ Finset.Icc 1 n, μ t + lam ≤ ∑ t ∈ Finset.Icc 1 n, X t ω} ≤
          ENNReal.ofReal (Real.exp (-2 * lam ^ 2 / ∑ t ∈ Finset.Icc 1 n, (b t - a t) ^ 2))) ∧
    ((∀ t ∈ Finset.Icc 1 n, (fun _ => μ t) ≤ᵐ[P] P[X t | ℱ (t - 1)]) →
      ∀ lam : ℝ, 0 < lam →
        P {ω | ∑ t ∈ Finset.Icc 1 n, X t ω ≤ ∑ t ∈ Finset.Icc 1 n, μ t - lam} ≤
          ENNReal.ofReal (Real.exp (-2 * lam ^ 2 / ∑ t ∈ Finset.Icc 1 n, (b t - a t) ^ 2))) := by
  subst hn
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.mem_singleton, forall_eq] at hab ⊢
  have hmeas : AEMeasurable (X 1) P :=
    ((hX 1).mono (ℱ.le 1)).measurable.aemeasurable
  have hint : Integrable (X 1) P := by
    refine Integrable.of_mem_Icc (a 1) (b 1) hmeas ?_
    filter_upwards [hab] with ω h using h
  have hce : ∫ ω, (P[X 1 | ℱ (1 - 1)]) ω ∂P = ∫ ω, X 1 ω ∂P := integral_condExp (ℱ.le _)
  constructor
  · intro hc lam hl
    have hE : ∫ ω, X 1 ω ∂P ≤ μ 1 := by
      rw [← hce]
      calc ∫ ω, (P[X 1 | ℱ (1 - 1)]) ω ∂P ≤ ∫ ω, μ 1 ∂P :=
            integral_mono_ae integrable_condExp (integrable_const _) hc
        _ = μ 1 := by simp
    exact one_side P (X 1) hmeas (a 1) (b 1) (μ 1) lam (by filter_upwards [hab] with ω h using h) hE hl
  · intro hc lam hl
    have hE : μ 1 ≤ ∫ ω, X 1 ω ∂P := by
      rw [← hce]
      calc μ 1 = ∫ ω, μ 1 ∂P := by simp
        _ ≤ ∫ ω, (P[X 1 | ℱ (1 - 1)]) ω ∂P :=
            integral_mono_ae (integrable_const _) integrable_condExp hc
    have h2 := one_side P (fun ω => -X 1 ω) hmeas.neg (-b 1) (-a 1) (-μ 1) lam
      (by filter_upwards [hab] with ω h using ⟨by linarith [h.2], by linarith [h.1]⟩)
      (by rw [integral_neg]; linarith) hl
    have hset : {ω | X 1 ω ≤ μ 1 - lam} = {ω | -μ 1 + lam ≤ -X 1 ω} := by
      ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
    rw [hset]
    convert h2 using 3
    ring
