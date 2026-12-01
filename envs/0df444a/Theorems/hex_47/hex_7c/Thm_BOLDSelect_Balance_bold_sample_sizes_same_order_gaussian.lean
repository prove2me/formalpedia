-- Prove2me | Theorems.hex_47.hex_7c.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_gaussian
-- name    : BOLDSelect.Balance.bold_sample_sizes_same_order_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:15:01.986829+00:00
-- url     : https://prove2.me/theorems/477c3967-2164-555e-a8ab-3a11ceb0f9b0
-- title:
--   BOLD sample sizes are of the same order for normal sampling distributions
-- statement:
--   Let $M>2$ alternatives have normal sampling distributions: alternative $x$ is sampled from $\mathcal N(\mu_x,\lambda_x^2)$ with $\lambda_x^2>0$, and the means $\mu_x$ are distinct. The observations $W^k_x$ ($x$ an alternative, $k\ge0$) are mutually independent with these laws. Let $(x^n)$ be any run of BOLD (Figure 1) that uses the normal plug-in rate functions $I_x(u;\theta)=(u-\theta)^2/(2\lambda_x^2)$, starting from arbitrary initial means $\theta^0$. Write $N^n_x$ for the number of samples of $x$ among the first $n$ allocations.
--
--   Then, almost surely, all sample sizes grow at the same rate: for all alternatives $x,y$,
--
--   $$
--   \limsup_{n\to\infty}\frac{N^n_x}{N^n_y}<\infty .
--   $$
--
--   This is Theorem 2 of the source for normal sampling distributions, without further assumptions. It shows that no alternative receives an asymptotically vanishing share of the budget.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variances `s x`; the ratio is computed in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 2, p. 3374, specialized to the normal example of §2, p. 3371.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_sample_sizes_same_order_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ x y : Fin M,
      limsup (fun n =>
        (sampleCount (fun m => X m ω) n x : ℝ≥0∞) /
          (sampleCount (fun m => X m ω) n y : ℝ≥0∞)) atTop < ⊤ := by sorry

end BOLDSelect.Balance
