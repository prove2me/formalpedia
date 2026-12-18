-- Prove2me | Theorems.hex_38.hex_04.Thm_RobustRegulation_demand_continuousOn
-- name    : RobustRegulation.demand_continuousOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:45.337739+00:00
-- url     : https://prove2.me/theorems/3804b2f6-bda1-55be-ad96-5a104b1f35c8
-- title:
--   Demand $D(p,\theta)$ is continuous in type on $\Theta$ (Berge)
-- statement:
--   In the main model of Kang's *Prices vs. Quantities: Robust Regulation*, the utility $u(q,\theta)$ is jointly continuous on $[0,A]\times\Theta$, where $\Theta=\prod_{i=1}^d[\underline\theta_i,\overline\theta_i]$ is the compact type rectangle. For a price $p\in\mathbb R$ and a type $\theta\in\Theta$, the demand $D(p,\theta)$ is the unique maximizer of $q\mapsto u(q,\theta)-pq$ over $[0,A]$.
--
--   **Claim.** For every price $p$, the map $\theta\mapsto D(p,\theta)$ is continuous on $\Theta$ (with the subspace topology).
--
--   This is the maximum theorem of Berge for a continuous objective on a compact constraint set with a unique maximizer. It implies that the laissez-faire allocation $D(c,\cdot)$, the floor and ceiling allocations $\max\{D(c,\theta),\underline q\}$ and $\min\{D(c,\theta),\overline q\}$, and the price allocations $D(c\mp\mu,\cdot)$ are Borel measurable on $\Theta$, hence admissible allocation functions.
--
--   **Formalization Note.** Continuity is `ContinuousOn (M.demand p) M.env.Θ`; outside $\Theta$ the demand field is unconstrained.
-- source:
--   Zi Yang Kang, Prices vs. Quantities: Robust Regulation, arXiv:2603.15832v2 (2026), Section 2.1 (model, printed pp. 6-8) and Section 3 (definition of D(p,theta), printed p. 11). Continuity is the maximum theorem (Berge) applied to the continuous objective u(q,theta)-pq on the compact [0,A] with a unique maximizer; it underlies the measurability of the paper's allocations D(c,.), max{D(c,.),floor}, min{D(c,.),ceiling}, D(c-mu,.), D(c+mu,.).

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory

namespace RobustRegulation
theorem demand_continuousOn (M : MainModel) (p : ℝ) : ContinuousOn (M.demand p) M.env.Θ := by sorry
end RobustRegulation
