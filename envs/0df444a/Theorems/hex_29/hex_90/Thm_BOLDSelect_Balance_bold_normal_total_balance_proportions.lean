-- Prove2me | Theorems.hex_29.hex_90.Thm_BOLDSelect_Balance_bold_normal_total_balance_proportions
-- name    : BOLDSelect.Balance.bold_normal_total_balance_proportions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:02:03.405156+00:00
-- url     : https://prove2.me/theorems/2990dd3d-6c4c-5321-a742-74f46fce83fa
-- title:
--   Normal case: BOLD proportions satisfy (7) up to $O(1/n)$, almost surely
-- statement:
--   For normal sampling distributions, BOLD's empirical sampling proportions satisfy the total balance condition (7) up to an error $O(1/n)$, almost surely.
--
--   Let $M>2$ alternatives have normal sampling distributions $F_x=\mathcal N(\mu_x,\lambda_x^2)$, $\lambda_x^2>0$, with distinct means and a unique best alternative $x^*$. Run BOLD (Figure 1) on independent samples, with arbitrary initial estimates $\theta^0$, and let $N^n_x$ be the number of samples of $x$ among the first $n$. Then, almost surely, there is a constant $C$ (depending on the sample path) such that for all sufficiently large $n$,
--
--   $$
--   \left|\left(\frac{N^n_{x^*}/n}{\lambda_{x^*}}\right)^2-\sum_{x\ne x^*}\left(\frac{N^n_x/n}{\lambda_x}\right)^2\right|\le\frac{C}{n}.
--   $$
--
--   Condition (7) of the source (p. 3371), $(\alpha_{x^*}/\lambda_{x^*})^2=\sum_{x\ne x^*}(\alpha_x/\lambda_x)^2$, is the normal form of the total balance condition (5) for the optimal static allocation. This result says that the empirical allocation $N^n/n$ of BOLD satisfies (7) up to $O(1/n)$ at every large time $n$. It is the allocation-level form of Theorem 3 (p. 3374) for normal distributions, with a rate.
--
--   **Formalization Note** The normal family is $\mathrm{Fam}_x(\theta)=\mathcal N(\theta,s_x)$ with `s x ≠ 0`, so $\lambda_x^2$ is `s x`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, condition (7), p. 3371 (normal form of total balance (5), from Glynn and Juneja 2004, Example 1); Theorem 3, p. 3374; remark on the normal case, p. 3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_normal_total_balance_proportions
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |((sampleCount (fun m => X m ω) n xstar : ℝ) / n) ^ 2 / s xstar -
        ∑ x ∈ Finset.univ.erase xstar, ((sampleCount (fun m => X m ω) n x : ℝ) / n) ^ 2 / s x|
        ≤ C / n := by sorry

end BOLDSelect.Balance
