-- Prove2me | Theorems.hex_34.hex_80.Thm_BOLDSelect_Balance_bold_total_balance_rate_gaussian_ae
-- name    : BOLDSelect.Balance.bold_total_balance_rate_gaussian_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:42:34.925185+00:00
-- url     : https://prove2.me/theorems/3480c42d-aba1-50fa-b960-6da26707654d
-- title:
--   Theorem 3 for normal distributions with rate: $|\Delta^n-1|=O(1/n)$ almost surely
-- statement:
--   Theorem 3 of the source for normal sampling distributions, with rate $O(1/n)$: almost surely, the total balance statistic of BOLD converges to $1$ at rate $O(1/n)$.
--
--   Let $M>2$ alternatives have normal sampling distributions $F_x=\mathcal N(\mu_x,\lambda_x^2)$, $\lambda_x^2>0$, with distinct means and a unique best alternative $x^*$. Run BOLD (Figure 1) on independent samples, with arbitrary initial estimates $\theta^0$, and let $u^n_{x^*,x}$ solve (10). Then, almost surely, there is a constant $C$ (depending on the sample path) such that for all sufficiently large $n$,
--
--   $$
--   \left|\ \sum_{x\ne x^*}\frac{I^n_{x^*}(u^n_{x^*,x})}{I^n_x(u^n_{x^*,x})}-1\right|\le\frac{C}{n}.
--   $$
--
--   This strengthens Theorem 3 of the source (p. 3374), which asserts convergence to $1$, in the normal case singled out on p. 3375. There the total balance condition "has no explicit dependence on the sample means and thus is much more tractable".
--
--   **Formalization Note** The left side is `balanceSum` (finite here, so its `toReal` is taken). The normal family is $\mathrm{Fam}_x(\theta)=\mathcal N(\theta,s_x)$ with `s x ≠ 0`. No further hypotheses are needed.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Theorem 3, p. 3374; remark on the normal case, p. 3375; Figure 1, condition (12) and normal form (14), p. 3372; Theorems 1-2, pp. 3373-3374

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_total_balance_rate_gaussian_ae
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |(balanceSum Fam (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar).toReal - 1| ≤ C / n := by sorry

end BOLDSelect.Balance
