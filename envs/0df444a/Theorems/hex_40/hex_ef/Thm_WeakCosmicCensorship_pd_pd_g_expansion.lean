-- Prove2me | Theorems.hex_40.hex_ef.Thm_WeakCosmicCensorship_pd_pd_g_expansion
-- name    : WeakCosmicCensorship.pd_pd_g_expansion
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T09:42:18.997174+00:00
-- url     : https://prove2.me/theorems/40ef29e1-b2d6-5ca8-8d54-b8dadc7d9551
-- title:
--   The second chart derivative of the metric in component form
-- statement:
--   The second coordinate derivative of the metric, expanded through the Christoffel symbols.  For a metric that is symmetric as a function of the point and whose determinant is a unit at every point, twice differentiable at $x$, with Christoffel symbols differentiable at $x$,
--   $$\begin{aligned}\partial_p\partial_q g_{\alpha\sigma}={}&\sum_\beta \partial_p\Gamma^\beta{}_{q\alpha}\,g_{\beta\sigma}+\sum_\beta \partial_p\Gamma^\beta{}_{q\sigma}\,g_{\alpha\beta}\\&+\sum_{\beta,\gamma}\Gamma^\beta{}_{q\alpha}\Gamma^\gamma{}_{p\beta}g_{\gamma\sigma}+\sum_{\beta,\gamma}\Gamma^\beta{}_{q\alpha}\Gamma^\gamma{}_{p\sigma}g_{\beta\gamma}\\&+\sum_{\beta,\gamma}\Gamma^\beta{}_{q\sigma}\Gamma^\gamma{}_{p\alpha}g_{\gamma\beta}+\sum_{\beta,\gamma}\Gamma^\beta{}_{q\sigma}\Gamma^\gamma{}_{p\beta}g_{\alpha\gamma}.\end{aligned}$$
--   This is metric compatibility $\partial_q g_{\alpha\sigma}=\sum_\beta\Gamma^\beta{}_{q\alpha}g_{\beta\sigma}+\sum_\beta\Gamma^\beta{}_{q\sigma}g_{\alpha\beta}$ differentiated once more.  It is the single input of first-pair antisymmetry of the Riemann tensor: the expansion for $(p,q)=(c,d)$ minus the expansion for $(d,c)$ is $R_{abcd}+R_{bacd}$ exactly, and it vanishes because mixed second derivatives of a $C^2$ function commute.  The three quadratic sums in the metric are what the Christoffel-squared terms of the Riemann tensor are matched against, which is why no $\partial\Gamma$ term survives the subtraction.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The second chart derivative of the metric, in component form: differentiating
metric compatibility once more with the product rule. -/
theorem pd_pd_g_expansion (g : MetricField) (x : Coords) (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (α σ p q : Fin 4) :
    pd p (fun y => pd q (fun z => g z α σ) y) x =
      (∑ β, pd p (christoffel g β q α) x * g x β σ)
        + (∑ β, pd p (christoffel g β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p β x * g x γ σ)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p σ x * g x β γ)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p α x * g x γ β)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p β x * g x α γ) := by
  sorry

end WeakCosmicCensorship
