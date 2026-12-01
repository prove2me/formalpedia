-- Prove2me | Theorems.hex_27.hex_ea.Thm_BOLDSelect_Balance_bold_same_order_of_consistent
-- name    : BOLDSelect.Balance.bold_same_order_of_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:39:36.432916+00:00
-- url     : https://prove2.me/theorems/27ea4872-eb5e-5f29-af54-3a63ef0c6c07
-- title:
--   Theorem 2 along a consistent run: all sample sizes are of the same order
-- statement:
--   Work in the setting of Theorem 1 of the paper. There are $M>2$ alternatives with distinct true means $\mu_x$ in the interiors of their boxes $H_x$, and the parameter-space convention and Assumptions 1–3 hold. The observations $W^k_x\in\Theta_x$ satisfy the strong law $\frac1k\sum_{j\le k}W^j_x\to\mu_x$ along the given path, and $\theta^0_x\in\Theta_x$. Let $x^0,x^1,\dots$ be a run of BOLD on this path, and suppose the run is consistent, i.e. $N^n_x\to\infty$ for every $x$ (the conclusion of Theorem 1). Then for any two alternatives $x$ and $y$,
--
--   $$\limsup_{n\to\infty}\frac{N^n_x}{N^n_y}<\infty .$$
--
--   This is Theorem 2 of the paper for a single consistent run: BOLD allocates $\Theta(n)$ samples to every alternative. Combined with Theorem 1 and the strong law of large numbers, it yields the almost-sure statement of Theorem 2.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3374, Theorem 2 (and the discussion preceding it)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_same_order_of_consistent
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ x y : Fin M,
      limsup (fun n => (sampleCount xs n x : ℝ≥0∞) / (sampleCount xs n y : ℝ≥0∞)) atTop < ⊤ := by sorry

end BOLDSelect.Balance
