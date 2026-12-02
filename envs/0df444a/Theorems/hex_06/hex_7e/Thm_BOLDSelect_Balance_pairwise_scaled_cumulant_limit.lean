-- Prove2me | Theorems.hex_06.hex_7e.Thm_BOLDSelect_Balance_pairwise_scaled_cumulant_limit
-- name    : BOLDSelect.Balance.pairwise_scaled_cumulant_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:33:53.089208+00:00
-- url     : https://prove2.me/theorems/067ed392-7f8e-51ba-9e26-c98d38e410da
-- title:
--   Gärtner–Ellis limit: $\frac1n\log E e^{n(\gamma_1\theta_x^n+\gamma_2\theta_y^n)}\to\alpha_1\Psi_x(\gamma_1/\alpha_1)+\alpha_2\Psi_y(\gamma_2/\alpha_2)$
-- statement:
--   **Existence of the limiting cumulant of the pair of sample means (the Gärtner–Ellis hypothesis behind (4)).**
--
--   Let $(W_{z,k})$ be the observation array: mutually independent, with $W_{z,k}\sim F_z$, where each $F_z$ is a probability law. Fix two alternatives $x\ne y$. Suppose that after $n$ stages $x$ and $y$ have received $m_1(n)$ and $m_2(n)$ samples, with
--   $$\frac{m_1(n)}{n}\to\alpha_1>0,\qquad \frac{m_2(n)}{n}\to\alpha_2>0.$$
--   Let $\theta^n_x$ and $\theta^n_y$ be the corresponding sample means, and let $\Psi_z(\gamma)=\log\mathbb E\,e^{\gamma W_z}$. Let $\gamma_1,\gamma_2$ be such that $\gamma_1/\alpha_1$ lies in the interior of the domain of the moment generating function of $F_x$, and $\gamma_2/\alpha_2$ in the interior of that of $F_y$. Then:
--
--   1. For all sufficiently large $n$, the scaled cumulant $\Lambda_n(\gamma_1,\gamma_2)=\log\mathbb E\,e^{n(\gamma_1\theta^n_x+\gamma_2\theta^n_y)}$ is finite.
--   2. The scaled cumulants converge:
--   $$\frac1n\log\mathbb E\,e^{n(\gamma_1\theta^n_x+\gamma_2\theta^n_y)}\longrightarrow\alpha_1\Psi_x(\gamma_1/\alpha_1)+\alpha_2\Psi_y(\gamma_2/\alpha_2).$$
--
--   This is the hypothesis of the Gärtner–Ellis theorem that the paper invokes on p. 3370 to derive the pairwise rate (4). The limit function is exactly the one whose Legendre transform is computed in `pairwise_cumulant_legendre`. The text before (3) notes that only minor technical nuisances arise when the allocation satisfies $N^n_x/n\to\alpha_x$ rather than $N^n_x=\alpha_xn$; this theorem settles that case for the cumulants.
--
--   **Formalization Note.** $\Psi$ is the platform's extended-real `logMGF`, and the limit is stated for its real part (`toReal`), which is legitimate because of item 1. The domain condition uses Mathlib's `integrableExpSet`; the continuity of the moment generating function on the interior of that set is Mathlib's `continuousOn_mgf`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis derivation of eq. (4) from log E(e^{γ1 θ^n_{x*} + γ2 θ^n_x}) = log E(e^{γ1 θ^n_{x*}}) + log E(e^{γ2 θ^n_x}), including the remark (before eq. (3)) that only minor technical nuisances arise when N^n_x/n → α_x

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_scaled_cumulant_limit {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (hF : ∀ x, IsProbabilityMeasure (F x))
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n : ℕ => (m₂ n : ℝ) / n) atTop (𝓝 α₂))
    (γ₁ γ₂ : ℝ) (hγ₁ : γ₁ / α₁ ∈ interior (integrableExpSet id (F x)))
    (hγ₂ : γ₂ / α₂ ∈ interior (integrableExpSet id (F y))) :
    (∀ᶠ n : ℕ in atTop, BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => γ₁ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
          γ₂ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n ≠ ⊤) ∧
    Tendsto (fun n : ℕ => (BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => γ₁ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
          γ₂ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n).toReal / n) atTop
      (𝓝 (α₁ * (BellWilliams2001.ThresholdPolicy.logMGF (F x) id (γ₁ / α₁)).toReal +
        α₂ * (BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ₂ / α₂)).toReal)) := by sorry

end BOLDSelect.Balance
