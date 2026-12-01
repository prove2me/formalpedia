-- Prove2me | Theorems.hex_27.hex_3c.Thm_BOLDSelect_Balance_strictMono_rateD_of_curvature
-- name    : BOLDSelect.Balance.strictMono_rateD_of_curvature
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:41:54.683043+00:00
-- url     : https://prove2.me/theorems/273ca2d2-d4f6-5c29-8828-b6c1af723036
-- title:
--   Strict monotonicity of $D_x$ from positive curvature
-- statement:
--   This shows that the strict convexity hypothesis used in the corrected versions of Theorems 3–4 follows from positive curvature of the rate function.
--
--   Let $x$ be an alternative whose family consists of probability measures. Suppose that at every point $(u,\theta)$ of the effective domain (the interior of the set where $I_x(u;\theta)<\infty$), $v\mapsto D_x(v;\theta)$ is differentiable at $u$ with positive derivative:
--
--   $$
--   D_x'(u;\theta)=\frac{\partial^2}{\partial u^2}I_x(u;\theta)>0 .
--   $$
--
--   Then for every $q$, the map $u\mapsto D_x(u;q)$ is strictly increasing on $\{u:(u,q)\in\operatorname{dom}\}$: if $(u,q)$ and $(v,q)$ lie in the effective domain and $u<v$, then
--
--   $$
--   D_x(u;q)<D_x(v;q).
--   $$
--
--   A step of independent interest is that the $u$-sections of the effective domain are intervals. This holds because $u\mapsto I_x(u;\theta)$, a Fenchel–Legendre transform, is convex for every $\theta$, so its finiteness set is convex in $u$ for each $\theta$. Strict convexity guarantees that equation (10) has a unique solution (p. 3371). Without it, a rate function may be affine on an interval, and (10) may have a continuum of solutions.
--
--   **Formalization Note** The curvature is an arbitrary function `D2 : ℝ → ℝ → ℝ`; the conclusion is the hypothesis `hS` (for this `x`) of the corrected theorems, without the restriction `q ∈ Θ x`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equation (10) and its unique solution, p. 3371. Supporting lemma for the corrected statements (strict convexity is an added hypothesis, not in the source).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem strictMono_rateD_of_curvature {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (D2 : ℝ → ℝ → ℝ)
    (hD2 : ∀ θ u, (u, θ) ∈ effDom Fam x →
      HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) :
    ∀ q u v, (u, q) ∈ effDom Fam x → (v, q) ∈ effDom Fam x → u < v →
      rateD Fam x u q < rateD Fam x v q := by sorry

end BOLDSelect.Balance
