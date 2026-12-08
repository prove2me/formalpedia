-- Prove2me | Theorems.hex_16.hex_43.Thm_BOLDSelect_Balance_pairwise_rate_min_at_balanced_tilt
-- name    : BOLDSelect.Balance.pairwise_rate_min_at_balanced_tilt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:51:23.464306+00:00
-- url     : https://prove2.me/theorems/16430677-2e69-508f-8806-79f5c207eb31
-- title:
--   Pairwise rate (4): the infimum of $\alpha_1I_1+\alpha_2I_2$ is attained at the balanced tilted mean (9)
-- statement:
--   **The infimum in the pairwise rate (4) is attained at the tilted mean that satisfies the balance condition (9).**
--
--   Let $F_1,F_2$ be probability measures on $\mathbb R$ with cumulant generating functions $\Lambda_i(l)=\log\int e^{lw}\,F_i(dw)$ and Cramér rate functions
--   $$I_i(v)=\sup_{l\in\mathbb R}\big(lv-\Lambda_i(l)\big)\in[0,\infty].$$
--   Let $l_1,l_2$ be interior points of the domains where $\Lambda_1$ and $\Lambda_2$ are finite, and suppose the two tilted laws have a common mean,
--   $$\Lambda_1'(l_1)=\Lambda_2'(l_2)=u .$$
--   Let $\alpha_1,\alpha_2\ge0$ satisfy the balance condition $\alpha_1l_1+\alpha_2l_2=0$. Then:
--
--   1. $u$ minimizes the weighted rate: for every $v\in\mathbb R$,
--   $$\alpha_1I_1(u)+\alpha_2I_2(u)\le\alpha_1I_1(v)+\alpha_2I_2(v);$$
--   2. consequently, for every set $S\ni u$,
--   $$\inf_{v\in S}\big[\alpha_1I_1(v)+\alpha_2I_2(v)\big]=\alpha_1\big(l_1u-\Lambda_1(l_1)\big)+\alpha_2\big(l_2u-\Lambda_2(l_2)\big).$$
--
--   In the paper (Section 2, p. 3370), the pairwise rate $\Gamma_x(\alpha)$ in (4) is the infimum over $u$ of $\alpha_{x^*}I_{x^*}(u)+\alpha_xI_x(u)$. Its minimizer is characterized by the first-order condition (9), and the minimal value equals the Gärtner–Ellis expression (3). This theorem is that characterization, for arbitrary families, without any convexity or differentiability assumption on the rate functions: the balance of the tilts is exactly the condition under which the common tilted mean $u$ is the minimizer.
--
--   **Formalization Note.** The rate function is `legendre (logMGF F id)`, an `EReal`. It is converted to $[0,\infty]$ with `toENNReal`, and the weights enter as `ENNReal.ofReal α`. The tilted mean is `deriv (cgf id F) l`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: equality of (3) and (4), the pairwise rate Gamma_x as an infimum over u of alpha_{x*} I_{x*}(u) + alpha_x I_x(u), with the minimiser characterised by the first-order (balance) condition (9)

import Theorems.hex_41.hex_79.Thm_BOLDSelect_Balance_legendre_logMGF_at_tilted_mean

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_rate_min_at_balanced_tilt (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁]
    [IsProbabilityMeasure F₂] (l₁ l₂ u : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id F₁)) (hl₂ : l₂ ∈ interior (integrableExpSet id F₂))
    (hu₁ : deriv (cgf id F₁) l₁ = u) (hu₂ : deriv (cgf id F₂) l₂ = u)
    (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hbal : α₁ * l₁ + α₂ * l₂ = 0) :
    (∀ v : ℝ,
      ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) u).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) u).toENNReal ≤
      ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) v).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) v).toENNReal) ∧
    ∀ S : Set ℝ, u ∈ S →
      (⨅ v ∈ S, ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) v).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) v).toENNReal) =
      ENNReal.ofReal (α₁ * (l₁ * u - cgf id F₁ l₁) + α₂ * (l₂ * u - cgf id F₂ l₂)) := by sorry

end BOLDSelect.Balance
