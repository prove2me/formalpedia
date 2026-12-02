-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_moments
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:33:33.715644+00:00
-- url     : https://prove2.me/submissions/76ebb8a1-83fa-42a6-a1f9-8928d87c1d3e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_b3.hex_a9.Thm_OfflineStochMatch_Attenuation_side_lc_two_U

namespace OfflineStochMatch.Attenuation.MomUAux

/-- `log (1 - x) ≤ -Σ_{k<d} x^{k+1}/(k+1)` for `0 ≤ x < 1`. -/
lemma log_one_sub_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (d : ℕ) :
    Real.log (1 - x) ≤ -∑ k ∈ Finset.range d, x ^ (k + 1) / (k + 1) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := sum_le_hasSum (Finset.range d) (fun k _ => by positivity) hs
  linarith

/-- `exp(Σ_{k<d} x^{k+1}/(k+1)) ≤ 1/(1-x)` for `0 ≤ x < 1`. -/
lemma exp_partial_le_inv (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (d : ℕ) :
    Real.exp (∑ k ∈ Finset.range d, x ^ (k + 1) / (k + 1)) ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have := log_one_sub_le x h0 h1 d
  calc Real.exp (∑ k ∈ Finset.range d, x ^ (k + 1) / (k + 1))
      ≤ Real.exp (-Real.log (1 - x)) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / (1 - x) := by rw [Real.exp_neg, Real.exp_log hpos, one_div]

/-- Removing one edge from the truncated-moment exponential costs at most `1/(1 - x_f)`. -/
lemma erase_le {ι : Type} [DecidableEq ι] (D : Finset ι) (x : ι → ℝ) (f : ι) (hf : f ∈ D)
    (hx0 : 0 ≤ x f) (hx1 : x f < 1) (d : ℕ) :
    Real.exp (-∑ k ∈ Finset.range d, (∑ g ∈ D.erase f, x g ^ (k + 1)) / (k + 1)) ≤
      Real.exp (-∑ k ∈ Finset.range d, (∑ g ∈ D, x g ^ (k + 1)) / (k + 1)) / (1 - x f) := by
  have hpos : 0 < 1 - x f := by linarith
  have hsplit : (∑ k ∈ Finset.range d, (∑ g ∈ D, x g ^ (k + 1)) / (k + 1)) =
      (∑ k ∈ Finset.range d, x f ^ (k + 1) / (k + 1)) +
        ∑ k ∈ Finset.range d, (∑ g ∈ D.erase f, x g ^ (k + 1)) / (k + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.add_sum_erase D _ hf, add_div]
  rw [hsplit, neg_add, Real.exp_add, le_div_iff₀ hpos]
  have h := exp_partial_le_inv (x f) hx0 hx1 d
  rw [le_div_iff₀ hpos] at h
  have hE := Real.exp_pos (-∑ k ∈ Finset.range d, (∑ g ∈ D.erase f, x g ^ (k + 1)) / (k + 1))
  have : Real.exp (-∑ k ∈ Finset.range d, x f ^ (k + 1) / (k + 1)) *
      Real.exp (∑ k ∈ Finset.range d, x f ^ (k + 1) / (k + 1)) = 1 := by
    rw [← Real.exp_add]; simp
  have hE2 := Real.exp_pos (-∑ k ∈ Finset.range d, x f ^ (k + 1) / (k + 1))
  have h3 : 1 - x f ≤ Real.exp (-∑ k ∈ Finset.range d, x f ^ (k + 1) / (k + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left h hE2.le]
  nlinarith [mul_le_mul_of_nonneg_left h3 hE.le]

end OfflineStochMatch.Attenuation.MomUAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.MomUAux in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, a g ^ (k + 1)) / (k + 1))
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D.erase f, (v * a g) ^ (k + 1)) / (k + 1)))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have key := side_lc_two_U D a p hp ha R c K Θ hR hc hK hΘ hbud
  have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := fun g hg =>
    ⟨(ha g hg).1, (ha g hg).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp g hg).1]))⟩
  have h2 : ∑ f ∈ D, p f * a f * (∫ v in (0 : ℝ)..1,
          Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D.erase f, (v * a g) ^ (k + 1)) / (k + 1))) ≤
      ∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, (v * a g) ^ (k + 1)) / (k + 1))
            / (1 - v * a f) := by
    apply Finset.sum_le_sum
    intro f hf
    rcases eq_or_lt_of_le (hp f hf).1 with h0 | hpos
    · rw [← h0]; simp
    have haf : a f < 1 := (ha f hf).2.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp f hf).1 (ha1 f hf).1)
    have hden : ∀ v ∈ Set.uIcc (0 : ℝ) 1, 1 - v * a f ≠ 0 := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have : v * a f < 1 := by nlinarith [hv.1, hv.2, (ha1 f hf).1]
      linarith
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply Continuous.intervalIntegrable; fun_prop
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div (by fun_prop) (by fun_prop) hden
    intro v hv
    have hx0 : 0 ≤ v * a f := mul_nonneg hv.1 (ha1 f hf).1
    have hx1 : v * a f < 1 := by nlinarith [hv.1, hv.2, (ha1 f hf).1]
    exact erase_le D (fun g => v * a g) f hf hx0 hx1 6
  linarith
