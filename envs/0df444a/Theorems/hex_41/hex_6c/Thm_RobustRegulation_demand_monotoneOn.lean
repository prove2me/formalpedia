-- Prove2me | Theorems.hex_41.hex_6c.Thm_RobustRegulation_demand_monotoneOn
-- name    : RobustRegulation.demand_monotoneOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:24.861928+00:00
-- url     : https://prove2.me/theorems/416cf66e-27b4-5020-8458-bd1ffaa35453
-- title:
--   Strict increasing differences make demand $D(p,\theta)$ nondecreasing in type
-- statement:
--   Consider the main demand model of Kang's *Prices vs. Quantities: Robust Regulation*: types $\theta$ lie in the product rectangle $\Theta=\prod_{i=1}^d[\underline\theta_i,\overline\theta_i]\subset\mathbb R^d$ ordered coordinatewise, consumption lies in $[0,A]$, and the utility $u(q,\theta)$ has strict increasing differences: for $0\le q_L<q_H\le A$ and $\theta_L\le\theta_H$ with $\theta_L\ne\theta_H$ in $\Theta$,
--   $$u(q_H,\theta_H)-u(q_L,\theta_H)>u(q_H,\theta_L)-u(q_L,\theta_L).$$
--   For a per-unit price $p\in\mathbb R$, let $D(p,\theta)$ be the unique maximizer of $u(q,\theta)-pq$ over $q\in[0,A]$.
--
--   **Claim.** For every price $p$, the demand $\theta\mapsto D(p,\theta)$ is nondecreasing on $\Theta$ in the coordinatewise order: if $\theta_L\le\theta_H$ in $\Theta$ then
--   $$D(p,\theta_L)\le D(p,\theta_H).$$
--
--   In particular the laissez-faire allocation $q^{LF}=D(c,\cdot)$ and the subsidy/tax allocations $D(c\mp\mu,\cdot)$ are nondecreasing, which the paper uses to show that its candidate optimal allocations belong to the class $\mathcal Q$ of nondecreasing allocations.
--
--   **Formalization Note.** `M.env.Nondecreasing f` is `MonotoneOn f M.env.Θ`; `M.demand p` is the model's demand field, constrained to be the unique maximizer on $\Theta$.
-- source:
--   Zi Yang Kang, Prices vs. Quantities: Robust Regulation, arXiv:2603.15832v2 (2026), Section 3.1, proof of Theorem 1, printed p. 14 (PDF p. 15): "Strict increasing differences imply that q^LF is nondecreasing"; the same step is used for D(c-mu,.) in the proof of Theorem 2 (printed p. 16) and D(c+mu,.) in Appendix A.3 (printed p. 34).

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory

namespace RobustRegulation
theorem demand_monotoneOn (M : MainModel) (p : ℝ) : M.env.Nondecreasing (M.demand p) := by sorry
end RobustRegulation
