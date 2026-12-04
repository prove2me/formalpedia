-- Prove2me | Theorems.hex_02.hex_08.Thm_FractionalTorusHeatTrace_epstein_zeta_convergent_regimes
-- name    : FractionalTorusHeatTrace.epstein_zeta_convergent_regimes
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:16:36.721203+00:00
-- url     : https://prove2.me/theorems/02080b25-cf2e-5724-87fe-b6ff3b6dddea
-- title:
--   Epstein-zeta small-$t$ expansion: entire convergence ($0 < \alpha < 1$) and finite radius ($\alpha = 1$)
-- statement:
--   Let $d \ge 1$ and let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with Epstein expansion coefficients $c_m(d,\Lambda,\alpha) = \operatorname{vol}(\mathbb{T}^d)\frac{(-1)^m}{m!}2^{m\alpha}\pi^{-d/2}\frac{\Gamma((d+m\alpha)/2)}{\Gamma(-m\alpha/2)}\zeta_\Lambda(d+m\alpha)$. Then:
--
--   1. For every $\alpha \in (0, 1)$, the series $\sum_{m=1}^\infty c_m(d,\Lambda,\alpha) z^m$ converges unconditionally for all $z \in \mathbb{R}$ and equals $\mathcal{Z}_{\Lambda,\alpha}(t) - \operatorname{Weyl}_{\Lambda,\alpha}(t)$ for all $t > 0$.
--   2. At $\alpha = 1$, $\sum_{m=1}^\infty c_m(d,\Lambda,1) t^m$ converges unconditionally for $|t| < \ell_{\min}(\Lambda)$, sums to $\mathcal{Z}_{\Lambda,1}(t) - \operatorname{Weyl}_{\Lambda,1}(t)$ for $0 < t < \ell_{\min}(\Lambda)$, and diverges for $|t| > \ell_{\min}(\Lambda)$.
--
--   This establishes the first two regimes of the exact transition at $\alpha = 1$.
--
--   **Formalization Note** Uses `HasSum` shifted to `m + 1` to index $m \ge 1$ cleanly without a zero-term branch.
-- source:
--   Open Problem target (Part 4, convergent regimes); Epstein 1903 (doi:10.1007/BF01444309)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem epstein_zeta_convergent_regimes
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ α : ℝ, 0 < α → α < 1 →
      (∀ z : ℝ, Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1))) ∧
      (∀ t : ℝ, 0 < t →
        HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
          (fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t))) ∧
    (∀ t : ℝ, |t| < shortestNonzeroLength Λ →
      Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) ∧
    (∀ t : ℝ, 0 < t → t < shortestNonzeroLength Λ →
      HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
        (fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t)) ∧
    (∀ t : ℝ, shortestNonzeroLength Λ < |t| →
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) := by sorry

end FractionalTorusHeatTrace
