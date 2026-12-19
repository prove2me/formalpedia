-- Prove2me | Theorems.hex_14.hex_c9.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique_general
-- name    : CarbonPricingTraffic.equilibrium_edge_loads_unique_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:37:48.695813+00:00
-- url     : https://prove2.me/theorems/14c9d905-af14-5eca-99e3-57beb7490526
-- title:
--   Unique equilibrium edge loads, emissions and travel times for strictly increasing separable costs
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a **strictly increasing** travel-time function $t_e:\mathbb R\to\mathbb R$ and a constant emission factor $g_e$. Paths have travel times $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$ and emissions $g_{i,p}=\sum_{e\in p}g_e$, where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Fix any price $\lambda$. Then any two Wardrop equilibria $x,y\in\mathrm{WE}(\lambda)$ satisfy
--
--   1. $x_e=y_e$ for every edge $e$;
--   2. $G(x)=G(y)$, where $G(z)=\sum_{i,p}g_{i,p}z_{i,p}$;
--   3. $\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}=\sum_{i,p}\tau_{i,p}(y)\,y_{i,p}$.
--
--   The proof of Theorem 5.2 uses this uniqueness for separable, piecewise affine, strictly increasing travel times. It holds for arbitrary strictly increasing separable travel times, with no continuity, convexity or differentiability assumption. Consequently the emission curve $\lambda\mapsto G(x(\lambda))$ and the travel-time curve are well defined, independently of which equilibrium is selected.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32 (uniqueness of equilibrium edge flows and total externalities)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Equilibrium edge loads, emissions and travel times are unique for strictly increasing separable
travel times** (generalization of the uniqueness statement in the proof of Theorem 5.2 of Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 32: "the
edge flows `x_e = ∑_i x_{i,e}` are unique and so are the corresponding total externalities `G(x)`",
from piecewise affine to arbitrary strictly increasing edge travel times). Let `E` be a finite set of
edges, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, every edge a strictly increasing
travel time `t_e`, and `g_e` edge emission factors; `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`,
`g_{i,p} = ∑_{e ∈ p} g_e`. For every price `λ`, any two Wardrop equilibria `x, y ∈ WE(λ)` have the
same edge loads, the same total emission `G` and the same total travel time `⟨τ(·), ·⟩`. -/
theorem equilibrium_edge_loads_unique_general (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ) (l : ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∀ x ∈ N.WE1 τ g0 l, ∀ y ∈ N.WE1 τ g0 l,
      (∀ e, load x e = load y e) ∧ N.G1 g0 x = N.G1 g0 y ∧
        ∑ ip, τ x ip * x ip = ∑ ip, τ y ip * y ip := by sorry

end CarbonPricingTraffic
