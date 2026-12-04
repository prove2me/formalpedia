-- Prove2me | Theorems.hex_3d.hex_78.Thm_RoughSurfaceScattering_laplacian_integral_Ioi_of_dominated
-- name    : RoughSurfaceScattering.laplacian_integral_Ioi_of_dominated
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T09:34:44.206676+00:00
-- url     : https://prove2.me/theorems/3d78e007-831a-5e23-8064-135c414b7c04
-- title:
--   Laplacian commutes with an integral over (0,infinity) under C^2 domination
-- statement:
--   Let $F:\mathbb R^2\times(0,\infty)\to\mathbb C$, $x\in\mathbb R^2$ and $\varepsilon>0$. Assume:
--   - $(y,t)\mapsto F(y,t)$ is $C^2$ on $B(x,\varepsilon)\times(0,\infty)$;
--   - there is $b\in L^1(0,\infty)$ such that for all $t>0$ and $y\in B(x,\varepsilon)$,
--   $$|F(y,t)|,\ \|D_yF(y,t)\|,\ \|D_y^2F(y,t)\|\le b(t).$$
--
--   Then
--   $$\Delta_x\int_0^\infty F(x,t)\,dt=\int_0^\infty\Delta_xF(x,t)\,dt,$$
--   and both $t\mapsto\Delta_xF(x,t)$ and $t\mapsto F(x,t)$ are integrable on $(0,\infty)$.
--
--   *Proof sketch.*
--   1. Joint continuity of $F$, $D_yF$ and $D_y^2F$ on the open set gives measurability in $t$. The bounds give integrability.
--   2. By `hasFDerivAt_integral_of_dominated_of_fderiv_le` (mean value theorem plus dominated convergence), $y\mapsto\int F(y,t)dt$ has derivative $\int D_yF(y,t)\,dt$ at every $y\in B(x,\varepsilon)$.
--   3. Apply the same lemma to $y\mapsto\int D_yF(y,t)\,dt$ on the ball, with the $D^2_y$ bound. This gives the second derivative at $x$ as $\int D^2_yF(x,t)\,dt$.
--   4. The Laplacian is the trace of the second derivative (sum over the standard basis). Evaluation at basis vectors commutes with the integral (`ContinuousLinearMap.integral_apply`).
-- source:
--   Standard differentiation under the integral sign (dominated convergence + mean value theorem), e.g. G. B. Folland, Real Analysis, 2nd ed., Thm 2.27; Mathlib `hasFDerivAt_integral_of_dominated_of_fderiv_le`. For the P_k^+ integrand: S. N. Chandler-Wilde and D. C. Hothersall, J. Sound Vib. 180 (1995) 705-724; C. Wu and J. Yang, arXiv:2406.06129v2, eq. (2.7)-(2.8).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Differentiating twice under `∫_0^∞` in `ℝ²`: if the integrand is jointly `C²` on
`B(x,ε) × (0,∞)` and it, its first and its second `y`-derivatives are dominated on the ball by
one integrable function of `t`, then the Laplacian commutes with the integral, and the
differentiated integrand is integrable. -/
theorem laplacian_integral_Ioi_of_dominated (F : R2 → ℝ → ℂ) (x : R2) (ε : ℝ) (hε : 0 < ε)
    (bound : ℝ → ℝ) (hbound : IntegrableOn bound (Set.Ioi 0))
    (hF : ContDiffOn ℝ 2 (fun p : R2 × ℝ => F p.1 p.2) (Metric.ball x ε ×ˢ Set.Ioi 0))
    (hle : ∀ t > 0, ∀ y ∈ Metric.ball x ε,
      ‖F y t‖ ≤ bound t ∧ ‖fderiv ℝ (fun y' => F y' t) y‖ ≤ bound t ∧
        ‖iteratedFDeriv ℝ 2 (fun y' => F y' t) y‖ ≤ bound t) :
    Laplacian.laplacian (fun y => ∫ t in Set.Ioi (0 : ℝ), F y t) x =
        ∫ t in Set.Ioi (0 : ℝ), Laplacian.laplacian (fun y => F y t) x ∧
      IntegrableOn (fun t => Laplacian.laplacian (fun y => F y t) x) (Set.Ioi 0) ∧
      IntegrableOn (fun t => F x t) (Set.Ioi 0) := by
  sorry

end RoughSurfaceScattering
