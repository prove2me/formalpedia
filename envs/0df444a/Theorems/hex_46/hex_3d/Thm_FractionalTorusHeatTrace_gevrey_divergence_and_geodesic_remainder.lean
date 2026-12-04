-- Prove2me | Theorems.hex_46.hex_3d.Thm_FractionalTorusHeatTrace_gevrey_divergence_and_geodesic_remainder
-- name    : FractionalTorusHeatTrace.gevrey_divergence_and_geodesic_remainder
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:16:47.489074+00:00
-- url     : https://prove2.me/theorems/463d38ff-873a-5633-b756-0d63b1c1f6c9
-- title:
--   Gevrey-$(\alpha-1)$ divergence and non-perturbative geodesic remainder ($1 < \alpha < 2$)
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice, and let $\alpha \in (1, 2)$. Then the Epstein-zeta expansion coefficients satisfy upper and (infinitely often) lower factorial bounds of Gevrey order $\alpha - 1$:
--
--   $$c\,r^{m+1}((m+1)!)^{\alpha-1} \le |c_{m+1}(d,\Lambda,\alpha)| \le C\,R^{m+1}((m+1)!)^{\alpha-1},$$
--
--   so the formal series diverges for every $t \neq 0$. Moreover, for every truncation order $M \in \mathbb{N}$ and $t > 0$,
--
--   $$\left|\mathcal{Z}_{\Lambda,\alpha}(t) - \operatorname{Weyl}_{\Lambda,\alpha}(t) - \sum_{m=1}^M c_m(d,\Lambda,\alpha)\,t^m\right| \le C_1 A^{M+1}((M+1)!)^{\alpha-1}\left(\frac{t}{\ell_{\min}(\Lambda)^\alpha}\right)^{M+1},$$
--
--   and for $t \in (0, t_0)$ an optimal choice of $M$ yields the non-perturbative lattice-geodesic remainder bound
--
--   $$\left|\mathcal{Z}_{\Lambda,\alpha}(t) - \operatorname{Weyl}_{\Lambda,\alpha}(t) - \sum_{m=1}^M c_m(d,\Lambda,\alpha)\,t^m\right| \le C_2 \exp\!\left(-c_{\mathrm{geo}}\left(\frac{\ell_{\min}(\Lambda)^\alpha}{t}\right)^{1/(\alpha-1)}\right).$$
--
--   This completes the tri-regime transition at $\alpha = 1$ and quantifies the superasymptotic geodesic remainder.
--
--   **Formalization Note** Lower coefficient bounds are stated over arbitrarily large indices `∀ N, ∃ m ≥ N` to accommodate isolated zeros of $\sin(\pi m \alpha / 2)$ when $\alpha$ is rational.
-- source:
--   Open Problem target (Part 4, divergent regime); Gevrey 1918 (doi:10.24033/asens.706)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem gevrey_divergence_and_geodesic_remainder
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ m : ℕ,
      |epsteinExpansionCoeff d Λ α (m + 1)| ≤
        C * R ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1)) ∧
    (∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ N : ℕ, ∃ m ≥ N,
      c * r ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1) ≤
        |epsteinExpansionCoeff d Λ α (m + 1)|) ∧
    (∀ t : ℝ, t ≠ 0 →
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))) ∧
    (∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
          (t / shortestNonzeroLength Λ ^ α) ^ (M + 1)) ∧
    (∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₂ * Real.exp (-c_geo * (shortestNonzeroLength Λ ^ α / t) ^ (1 / (α - 1)))) := by sorry

end FractionalTorusHeatTrace
