-- Prove2me | Theorems.hex_01.hex_4d.Thm_FoundationsML_MultiClass_deep_boosting_theorem1_complexity_term_asymptotics
-- name    : FoundationsML.MultiClass.deep_boosting_theorem1_complexity_term_asymptotics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:16:25.973523+00:00
-- url     : https://prove2.me/theorems/014dce73-ed38-58d6-afd6-a9224ca218a6
-- title:
--   Order of the confidence terms in the multi-class DeepBoost margin bound: $O\big(\sqrt{\tfrac{\log p}{\rho^2m}\log\tfrac{\rho^2c^2m}{4\log p}}\big)$
-- statement:
--   This is the asymptotic simplification that follows Theorem 1 of Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 2).
--
--   **Setting.** Theorem 1 bounds the generalization error of a convex ensemble $f=\sum_t\alpha_th_t$ of base functions drawn from $p\ge2$ families with $c\ge2$ classes at margin $\rho>0$. Besides the empirical margin loss and the Rademacher term $\frac{8c}{\rho}\sum_t\alpha_t\mathfrak R_m(\Pi_1(H_{k_t}))$, the bound contains the two confidence terms
--   $$
--   G(m)=\frac{2}{c\rho}\sqrt{\frac{\log p}{m}}+\sqrt{\Big\lceil\frac4{\rho^2}\log\Big(\frac{c^2\rho^2m}{4\log p}\Big)\Big\rceil\frac{\log p}{m}+\frac{\log(2/\delta)}{2m}},
--   $$
--   where $\delta>0$ is the confidence parameter.
--
--   **Statement.** For fixed $c,p\ge2$, $\rho>0$ and $\delta>0$, as $m\to\infty$,
--   $$
--   G(m)=O\bigg(\sqrt{\frac{\log p}{\rho^2m}\,\log\Big[\frac{\rho^2c^2m}{4\log p}\Big]}\bigg).
--   $$
--
--   This is the form in which the paper states its conclusion $R(f)\le\widehat R_{S,\rho}(f)+\frac{8c}{\rho}\sum_t\alpha_t\mathfrak R_m(H_{k_t})+O\big(\sqrt{\frac{\log p}{\rho^2m}\log[\frac{\rho^2c^2m}{4\log p}]}\big)$. It shows that the price of combining $p$ families is only logarithmic in $p$.
--
--   **Formalization Note.** The sample size $m$ ranges over $\mathbb N$ and the ceiling is `Nat.ceil`. Both agree with the real ceiling once the logarithm is nonnegative, which holds for all large $m$.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 2, Theorem 1 and the simplified form stated right after it ('Thus, R(f) <= ... + O(sqrt(log p/(rho^2 m) log[rho^2 c^2 m/(4 log p)]))')

import Mathlib

namespace FoundationsML.MultiClass

open Filter Asymptotics in
theorem deep_boosting_theorem1_complexity_term_asymptotics (c p : ℕ) (hc : 2 ≤ c) (hp : 2 ≤ p) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    let G : ℕ → ℝ := fun m => 2 / (c * ρ) * Real.sqrt (Real.log p / m) +
      Real.sqrt (⌈4 / ρ ^ 2 * Real.log ((c : ℝ) ^ 2 * ρ ^ 2 * m / (4 * Real.log p))⌉₊ * Real.log p / m +
        Real.log (2 / δ) / (2 * m))
    G =O[atTop] (fun m : ℕ =>
      Real.sqrt (Real.log p / (ρ ^ 2 * m) * Real.log (ρ ^ 2 * (c : ℝ) ^ 2 * m / (4 * Real.log p)))) := by sorry

end FoundationsML.MultiClass
