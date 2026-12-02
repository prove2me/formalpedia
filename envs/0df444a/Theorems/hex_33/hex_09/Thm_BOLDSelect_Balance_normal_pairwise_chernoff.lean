-- Prove2me | Theorems.hex_33.hex_09.Thm_BOLDSelect_Balance_normal_pairwise_chernoff
-- name    : BOLDSelect.Balance.normal_pairwise_chernoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:26:59.564205+00:00
-- url     : https://prove2.me/theorems/3309e76a-ff90-5743-ad7d-edb4cd889f26
-- title:
--   Normal: $P(\theta_x\le\theta_y)\le e^{-(\mu_x-\mu_y)^2/(2(\lambda_x^2/m_1+\lambda_y^2/m_2))}$ for all $m_1,m_2$
-- statement:
--   **Normal case: the pairwise error probability is at most $e^{-\Gamma_x}$ for every finite sample size.**
--
--   Suppose the observations are normal: $W_{z,k}\sim\mathcal N(\mu_z,\lambda_z^2)$ with known variances $\lambda_z^2>0$, all mutually independent. Let $x\ne y$ be two alternatives with $\mu_y\le\mu_x$. Let $\theta_x$ and $\theta_y$ be the sample means of the first $m_1\ge1$ observations of $x$ and the first $m_2\ge1$ observations of $y$. Then
--   $$P(\theta_x\le\theta_y)\le\exp\left(-\frac{(\mu_x-\mu_y)^2}{2\left(\lambda_x^2/m_1+\lambda_y^2/m_2\right)}\right).$$
--
--   With $x=x^*$, $m_1=N_{x^*}$ and $m_2=N_x$, the exponent is exactly the normal pairwise rate of (4) and (8) evaluated at the counts,
--   $$\Gamma_x(N_{x^*},N_x;\mu)=\frac{(\mu_{x^*}-\mu_x)^2}{2\left(\lambda_{x^*}^2/N_{x^*}+\lambda_x^2/N_x\right)}.$$
--   So the probability of the pairwise comparison error is bounded by $e^{-\Gamma_x}$ for every finite $n$, and not only asymptotically as in (3). In particular, with $N=\alpha n$ the bound reads $P(\theta^n_{x^*}\le\theta^n_x)\le e^{-n\Gamma_x(\alpha_{x^*},\alpha_x;\mu)}$. This matches the asymptotic rate of `normal_pairwise_ldp` without any subexponential prefactor.
--
--   **Formalization Note.** The variances are `s z` $=\lambda_z^2$, and the family `Fam z θ = gaussianReal θ (s z)` is the normal family of the paper's example on p. 3371.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3370-3371: eqs. (3)-(4) and the normal example I_x(u; μ_x) = (u − μ_x)^2/(2λ_x^2) (Example 1 of Glynn and Juneja 2004), which gives Γ_x = (μ_x − μ_{x*})^2/(2(λ_{x*}^2/α_{x*} + λ_x^2/α_x)) as in (8)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_pairwise_chernoff {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (x y : Fin M) (hxy : x ≠ y) (hμ : μ y ≤ μ x) (m₁ m₂ : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤ (∑ k ∈ Finset.range m₂, W y k ω) / m₂} ≤
      ENNReal.ofReal (Real.exp (-((μ x - μ y) ^ 2 /
        (2 * ((s x : ℝ) / m₁ + (s y : ℝ) / m₂))))) := by sorry

end BOLDSelect.Balance
