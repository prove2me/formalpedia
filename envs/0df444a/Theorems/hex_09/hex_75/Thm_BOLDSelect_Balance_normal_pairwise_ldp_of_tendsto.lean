-- Prove2me | Theorems.hex_09.hex_75.Thm_BOLDSelect_Balance_normal_pairwise_ldp_of_tendsto
-- name    : BOLDSelect.Balance.normal_pairwise_ldp_of_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:45:09.115933+00:00
-- url     : https://prove2.me/theorems/09757289-6115-5336-807a-24d2e4651ad8
-- title:
--   Normal: $-\frac1n\log P(\theta_x^n<\theta_y^n)\to\frac{(\mu_x-\mu_y)^2}{2(\lambda_x^2/\alpha_1+\lambda_y^2/\alpha_2)}$ when $N^n/n\to\alpha$
-- statement:
--   **Normal pairwise rate (3) = (8) for any allocation with $N^n/n\to\alpha$.**
--
--   Suppose the observations are normal: $W_{z,k}\sim\mathcal N(\mu_z,\lambda_z^2)$ with known variances $\lambda_z^2>0$, all mutually independent. Let $x\ne y$ with $\mu_y<\mu_x$. Suppose that after $n$ stages $x$ and $y$ have received $m_1(n)$ and $m_2(n)$ samples, where
--   $$\frac{m_1(n)}{n}\to\alpha_1>0,\qquad\frac{m_2(n)}{n}\to\alpha_2>0.$$
--   Let $\theta^n_x$ and $\theta^n_y$ be the corresponding sample means. Then
--   $$-\frac1n\log P\big(\theta^n_x<\theta^n_y\big)\longrightarrow\frac{(\mu_x-\mu_y)^2}{2\left(\lambda_x^2/\alpha_1+\lambda_y^2/\alpha_2\right)}.$$
--
--   With $x=x^*$ and $y$ a suboptimal alternative, the limit is the pairwise rate $\Gamma_y(\alpha_{x^*},\alpha_y;\mu)$ of (3), which for normal distributions has the closed form appearing in (8). The paper derives (3) assuming $N^n_x=\alpha_xn$ exactly, and remarks that "only minor technical nuisances are needed to handle the case where $N^n_x/n\to\alpha_x$" (p. 3370). This theorem carries out that extension in the normal case, generalizing `normal_pairwise_ldp`, where the variance was exactly $\lambda^2/n$.
--
--   **Formalization Note.** The variances are `s z` $=\lambda_z^2$ and `Fam z θ = gaussianReal θ (s z)`. The sample sizes $m_1(n)$ and $m_2(n)$ are deterministic sequences, and `P.real` is the real-valued probability.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3370-3371: eq. (3) Γ_x = −lim (1/n) log P(θ^n_{x*} < θ^n_x), the remark that only minor technical nuisances are needed when N^n_x/n → α_x, and the normal example giving the closed form in (8)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_pairwise_ldp_of_tendsto {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (x y : Fin M) (hxy : x ≠ y) (hμ : μ y < μ x)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n : ℕ => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n <
        (∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n}) / n) atTop
      (𝓝 ((μ x - μ y) ^ 2 / (2 * ((s x : ℝ) / α₁ + (s y : ℝ) / α₂)))) := by sorry

end BOLDSelect.Balance
