-- Prove2me | Theorems.hex_1f.hex_69.Thm_AvramDividend_Classical_avram_wave7_02_original_BV_initial_atom_discounted_grid_sampled_nonnegative_budget
-- name    : AvramDividend.Classical.avram_wave7_02_original_BV_initial_atom_discounted_grid_sampled_nonnegative_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T18:58:34.09803+00:00
-- url     : https://prove2.me/theorems/1f699f37-4f64-4d4a-9945-f5eaef8ba55a
-- title:
--   Actual source time-zero Stieltjes atom plus discounted full right-payment grid with sampled reserve nonnegativity only
-- statement:
--   For the original BV Levy reserve, exact time-zero dividend-measure singleton and canonical hjump, a compact positive discounted finite grid with nonnegative w only at the actual sampled postpayment reserves has a complete initial right atom plus later full right-dividend cash and terminal candidate-value budget. It composes the sampled-only finite-grid source chain theorem with the independently Proved original time-zero atom, preserving real source jumps, simultaneous right payouts and all actual D path increments. No global w nonnegativity on the entire spatial strip is required. The stochastic compensated generator expectation and limit to the full Stieltjes integral are separate.
-- source:
--   New sampled-nonnegativity discounted BV source grid plus original exact time-zero atom 0315346e, avoiding the formerly global spatial w>=0 premise.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_bf.hex_f0.Thm_AvramDividend_Classical_avram_wave7_02_original_BV_discounted_full_right_dividend_grid_sampled_nonnegative_budget
import Theorems.hex_03.hex_15.Thm_AvramDividend_Classical_avram_wave7_02_original_initial_postpayment_HJB_value_and_full_stieltjes_singleton
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
open AvramDividend.Classical
noncomputable section

theorem AvramDividend.Classical.avram_wave7_02_original_BV_initial_atom_discounted_grid_sampled_nonnegative_budget
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (C : ℝ≥0∞) (hC : 0 < C) (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω -
            (rightLimit D t ω - D t ω)))
    (a b L : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbC : ENNReal.ofReal b ≤ C) (hL1 : 1 ≤ L)
    (hLip : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b,
      |w y - w z| ≤ L * |y - z|)
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ᵐ ω ∂P, ∀ (u : ℕ → ℝ≥0), Monotone u →
      u 0 = 0 →
      (∀ n, x + X.X (u n) ω - rightLimit D (u n) ω ∈ Icc a b) →
      (∀ n, 0 ≤ w (x + X.X (u n) ω - rightLimit D (u n) ω)) →
      ∀ n,
        rightLimit D 0 ω +
        (∑ i ∈ Finset.range n,
          Real.exp (-(q * (u (i + 1) : ℝ))) *
            (rightLimit D (u (i + 1)) ω - rightLimit D (u i) ω)) +
        Real.exp (-(q * (u n : ℝ))) *
          w (x + X.X (u n) ω - rightLimit D (u n) ω) ≤
        w x +
        (∑ i ∈ Finset.range n,
          Real.exp (-(q * (u (i + 1) : ℝ))) *
            (L * (((u (i + 1) : ℝ) - (u i : ℝ)) * X.drift))) := by sorry
