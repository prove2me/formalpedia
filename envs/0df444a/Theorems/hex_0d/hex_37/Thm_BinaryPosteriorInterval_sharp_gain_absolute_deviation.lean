-- Prove2me | Theorems.hex_0d.hex_37.Thm_BinaryPosteriorInterval_sharp_gain_absolute_deviation
-- name    : BinaryPosteriorInterval.sharp_gain_absolute_deviation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T14:50:34.947665+00:00
-- url     : https://prove2.me/theorems/0d378f22-c43b-51db-a465-2cd1df28e8e8
-- title:
--   Sharp absolute-deviation bound for binary Bayes gain on a posterior interval
-- statement:
--   Let $Q$ be an integrable fine posterior on a probability space, with $0\leq \ell\leq Q\leq u\leq 1$ almost surely and mean $p\geq 1/2$. The increase in mean optimal binary classification accuracy over the coarse decision is $\Delta=\mathbb E(1-2Q)_+$. If $\ell<1/2$ and $p<u$, then
--
--   $$\Delta\leq\frac{1-2\ell}{2(p-\ell)}\,\mathbb E|Q-p|.$$
--
--   The bound is attained with strictly positive mean absolute deviation by a distribution on the two endpoints. If $\ell\geq 1/2$ or $u=p$, the gain is zero. No variance is prescribed.
-- source:
--   Binary posterior refinement, 29 November 2026, sharp interval-coefficient calculation and its two-endpoint equality example.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory

theorem BinaryPosteriorInterval.sharp_gain_absolute_deviation :
  ∀ (l p u : ℝ), 0 ≤ l → l ≤ p → 1/2 ≤ p → p ≤ u → u ≤ 1 →
    (let C := (1-2*l)/(2*(p-l));
     (l < 1/2 → p < u →
       (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (Q : Ω → ℝ), Integrable Q μ → (∀ᵐ x ∂μ, l ≤ Q x ∧ Q x ≤ u) →
          (∫ x, Q x ∂μ) = p →
          (∫ x, max (1-2*Q x) 0 ∂μ) ≤ C * ∫ x, |Q x - p| ∂μ) ∧
       (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧ a*l+b*u=p ∧
          0 < a*|l-p|+b*|u-p| ∧
          a*max (1-2*l) 0+b*max (1-2*u) 0 = C*(a*|l-p|+b*|u-p|))) ∧
     ((1/2 ≤ l ∨ u = p) → ∀ {Ω : Type} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Ω → ℝ), Integrable Q μ →
        (∀ᵐ x ∂μ, l ≤ Q x ∧ Q x ≤ u) → (∫ x, Q x ∂μ) = p →
        (∫ x, max (1-2*Q x) 0 ∂μ) = 0)) := by sorry
