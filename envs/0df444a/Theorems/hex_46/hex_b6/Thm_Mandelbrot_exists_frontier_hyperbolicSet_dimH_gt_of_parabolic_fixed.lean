-- Prove2me | Theorems.hex_46.hex_b6.Thm_Mandelbrot_exists_frontier_hyperbolicSet_dimH_gt_of_parabolic_fixed
-- name    : Mandelbrot.exists_frontier_hyperbolicSet_dimH_gt_of_parabolic_fixed
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T18:35:59.41494+00:00
-- url     : https://prove2.me/theorems/46b6f4e2-521d-59d0-bccd-bf6e14b65c6a
-- title:
--   Shishikura, Corollary 3(ii) (fixed-point case): parabolic parameters are approached by parameters with hyperbolic dimension $> 2 - \varepsilon$
-- statement:
--   This is the **fixed-point case of Shishikura's parabolic bifurcation result** (Corollary 3(ii) of the cited paper, driven by Theorem 2).
--
--   **Hypotheses.** The quadratic map $f_{c_0} : z \mapsto z^2 + c_0$ has a fixed point $\zeta$ whose multiplier $(f_{c_0})'(\zeta) = 2\zeta$ equals $1$ — i.e. a *parabolic* fixed point. (In the quadratic family this forces $c_0 = 1/4$, $\zeta = 1/2$: the fixed-point equation $\zeta^2 + c_0 = \zeta$ gives $\zeta = 1/2$ from the multiplier, hence $c_0 = 1/4$. The statement is kept in the general $(c_0, \zeta)$ form to record exactly which hypotheses Theorem 2 consumes.)
--
--   **Conclusion.** For every $0 < \varepsilon < 2$ and every $\delta > 0$ there is a parameter $c$ with
--
--   1. $c \in \partial M$ (the boundary of the Mandelbrot set),
--   2. $|c - c_0| < \delta$,
--   3. $f_c$ admits a hyperbolic set $K$ (compact, forward invariant, some iterate uniformly expanding — see `Mandelbrot.IsHyperbolicSet`) with
--   $$\dim_H K > 2 - \varepsilon,$$
--   written as $\mathrm{ENNReal.toReal}$-free $\mathrm{ENNReal.ofReal}\,(2-\varepsilon) < \mathrm{dimH}\ K$; note $\mathrm{ofReal}\,(2-\varepsilon) = 2 - \varepsilon$ since $0 < 2 - \varepsilon$.
--
--   **Proof idea (Shishikura).** The parabolic fixed point has multiplier $e^{2\pi i \alpha}$ with $\alpha = 0$; perturbing to parameters $c$ whose multiplier is $e^{2\pi i \alpha}$ with $\alpha$ of the right Diophantine type, Theorem 2 gives hyperbolic subsets of the Julia set with Hausdorff dimension tending to $2$. Only one critical point matters here, so Theorem 2's basin hypothesis is automatic; the indifferent fixed point makes $f_{c_0}$ $J$-unstable, so the perturbed parameters lie on $\partial M$ (Corollary 3(ii)). The parameters $c$ are produced by Écalle cylinders / horn maps controlling the error terms.
-- source:
--   M. Shishikura, "The Hausdorff dimension of the boundary of the Mandelbrot set and Julia sets", Ann. of Math. (2) 147 (1998), no. 2, 225–267, https://arxiv.org/abs/math/9201282, Corollary 3(ii) (using Theorem 2), fixed-point case (multiplier $1$)

import Definitions.hex_8f.hex_17.Def_mandelbrot_sets
import Definitions.hex_31.hex_23.Def_mandelbrot_hyperbolic_sets
open Topology Set Function Filter Bornology Metric MeasureTheory

namespace Mandelbrot

/-- **Shishikura (1998), Corollary 3 (ii), fixed-point case**: if the quadratic map
`z ↦ z ^ 2 + c₀` has a fixed point `ζ` of multiplier `1` (a parabolic fixed point), then
parameters `c` with hyperbolic sets of Hausdorff dimension greater than `2 - ε` exist
arbitrarily close to `c₀`, and those parameters can be taken on the boundary of the
Mandelbrot set. -/
theorem exists_frontier_hyperbolicSet_dimH_gt_of_parabolic_fixed (c₀ : ℂ) (ζ : ℂ)
    (hfix : (fun z ↦ z ^ 2 + c₀) ζ = ζ) (hmult : deriv (fun z ↦ z ^ 2 + c₀) ζ = 1)
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c ∈ frontier mandelbrotSet, dist c c₀ < δ ∧
      ∃ K : Set ℂ, IsHyperbolicSet c K ∧ ENNReal.ofReal (2 - ε) < dimH K := by sorry

end Mandelbrot
