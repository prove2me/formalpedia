-- Prove2me | Theorems.hex_0b.hex_d0.Thm_FractionalTorusHeatTrace_epsteinExpansionCoeff_gevrey_bounds_and_divergence
-- name    : FractionalTorusHeatTrace.epsteinExpansionCoeff_gevrey_bounds_and_divergence
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T12:44:00.920826+00:00
-- url     : https://prove2.me/theorems/0bd0f58e-6bef-5f18-b6f5-2020162125f2
-- title:
--   Gevrey-$(\alpha-1)$ coefficient bounds and universal divergence ($1 < \alpha < 2$)
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice of torus covolume $\operatorname{vol}(\mathbb{T}^d) = \operatorname{covol}(\Lambda)$, and let $\alpha \in (1, 2)$. For $m \ge 1$, let
--
--   $$
--   c_m(d, \Lambda, \alpha) = \operatorname{vol}(\mathbb{T}^d)\,\frac{(-1)^m}{m!}\,2^{m\alpha}\pi^{-d/2}\,\frac{\Gamma\!\left(\frac{d + m\alpha}{2}\right)}{\Gamma\!\left(-\frac{m\alpha}{2}\right)}\,\zeta_\Lambda(d + m\alpha)
--   $$
--
--   denote the $m$-th Epstein-zeta expansion coefficient of the fractional torus heat trace $\mathcal{Z}_{\Lambda,\alpha}(t)$, where $\zeta_\Lambda(s) = \sum_{n \in \Lambda \setminus \{0\}} \|n\|^{-s}$ is the Epstein zeta function of $\Lambda$. Then:
--
--   1. There exist constants $C, R > 0$ such that for all $m \in \mathbb{N}$,
--
--   $$
--   |c_{m+1}(d, \Lambda, \alpha)| \le C\,R^{m+1}\,((m+1)!)^{\alpha - 1}.
--   $$
--
--   2. There exist constants $c, r > 0$ such that for every $N \in \mathbb{N}$, there exists $m \ge N$ satisfying
--
--   $$
--   c\,r^{m+1}\,((m+1)!)^{\alpha - 1} \le |c_{m+1}(d, \Lambda, \alpha)|.
--   $$
--
--   3. For every $t \neq 0$, the formal power series $\sum_{m=0}^\infty c_{m+1}(d, \Lambda, \alpha)\,t^{m+1}$ fails to converge unconditionally in $\mathbb{R}$.
--
--   This establishes the sharp Gevrey-$(\alpha - 1)$ factorial growth and zero radius of convergence of the small-$t$ fractional heat-trace expansion in the super-ballistic regime $1 < \alpha < 2$.
--
--   **Formalization Note** The lower coefficient bound is quantified over arbitrarily large indices `∀ N, ∃ m ≥ N` to accommodate isolated indices where $-m\alpha/2 \in \mathbb{Z}_{\le 0}$ makes $\Gamma(-m\alpha/2) = 0$ (and hence $c_m = 0$ by total division-by-zero conventions) when $\alpha$ is rational.
-- source:
--   Open Problem target (Part 4, divergent regime, Claims 1-3); Gevrey 1918 (doi:10.24033/asens.706)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem epsteinExpansionCoeff_gevrey_bounds_and_divergence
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
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))) := by sorry

end FractionalTorusHeatTrace
