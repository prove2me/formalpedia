-- Prove2me | Theorems.hex_3a.hex_8d.Thm_CarbonPricingTraffic_corollary_4_1_arbitrary_travel_times
-- name    : CarbonPricingTraffic.corollary_4_1_arbitrary_travel_times
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:32:42.59951+00:00
-- url     : https://prove2.me/theorems/3a8dd147-01a3-5531-83a5-a9af2b0f0b8e
-- title:
--   Corollary 4.1 for arbitrary travel times (Pareto-minimal budgets)
-- statement:
--   Let the travel times $\tau$ be **arbitrary**, let the externality functions be constant and nonnegative, $g_{i,p,j}(x)=g^0_{i,p,j}\ge0$, for a finite set $J$ of classes, and let $B\in\mathbb R^J$ be a **Pareto-minimal** budget vector: $B$ is feasible, and no feasible budget $B'\le B$ differs from $B$. Then for every feasible flow $x\in F$ the following are equivalent:
--
--   1. $x$ is implementable, i.e. $x\in\mathrm{WE}(\lambda)$ for some $\lambda\in\mathbb R^J_{\ge0}$, and $x$ respects $B$, i.e. $G_j(x)\le B_j$ for all $j$;
--   2. $x$ respects $B$ and solves the budget-constrained variational inequality
--   $$\langle\tau(x),\,y-x\rangle\ge0\qquad\text{for every }y\in F\text{ with }G_j(y)\le B_j\text{ for all }j.$$
--
--   Corollary 4.1 of the paper proves this equivalence, with condition 2 replaced by optimality for (P) ($\min\Phi(x)$ subject to $x\in F$, $G(x)\le B$), under the assumption that $\tau$ has a convex potential $\Phi$. For a convex potential, optimality for (P) is equivalent to the variational inequality above. The present statement shows that no potential is needed: for Pareto-minimal budgets, the implementable budget-respecting flows are exactly the equilibria of the traffic game restricted to the budget set.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.1, p. 21; generalized from convex potentials to arbitrary travel times via the variational inequality

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Corollary 4.1 for arbitrary travel times** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.1, p. 21, which assumes a
convex potential `Φ` of `τ` and characterizes the implementable flows respecting a Pareto-minimal
budget as the optimal solutions of (P); here no potential, monotonicity or continuity is assumed).
Let the externalities be constant and nonnegative, `g_{i,p,j} = g0 j (i,p) ≥ 0`, and let `B` be a
Pareto-minimal budget vector. Then a feasible flow `x` is implementable and respects `B` if and
only if it respects `B` and solves the variational inequality `⟨τ(x), y − x⟩ ≥ 0` for all feasible
`y` respecting `B`. -/
theorem corollary_4_1_arbitrary_travel_times (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ)
    (hB : N.ParetoMinimal (Inst.constExt g0) B) :
    ∀ x ∈ N.feasible,
      (N.FlowImplementable τ (Inst.constExt g0) x ∧ N.Respects (Inst.constExt g0) B x) ↔
        (N.Respects (Inst.constExt g0) B x ∧
          ∀ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y →
            ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by sorry

end CarbonPricingTraffic
