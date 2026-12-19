-- Prove2me | Theorems.hex_34.hex_94.Thm_CarbonPricingTraffic_section_7_revenue_maximizing_price
-- name    : CarbonPricingTraffic.section_7_revenue_maximizing_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:56:24.326765+00:00
-- url     : https://prove2.me/theorems/3494768e-7ccb-5041-b783-c5add43ef23a
-- title:
--   A revenue-maximizing carbon price exists when every commodity has a clean route
-- statement:
--   This theorem shows that the carbon revenue curve of an edge network attains its maximum when every commodity has an emission-free route. It combines the continuity of the emission curve (Section 6.2) with the high-price threshold, and it relates to the toll-revenue questions of Section 1.2.
--
--   Let $E$ be a finite set of edges. Every edge $e$ has a continuous, strictly increasing travel time $t_e$ with $t_e(0)\ge0$, and an emission factor $g_e\ge0$. Path travel times and emissions are additive along the edges,
--   $$\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e),\qquad g_{i,p}=\sum_{e\in p}g_e,$$
--   where $x_e$ is the load on edge $e$. Assume every commodity $i$ has a path $p\in P_i$ with $g_{i,p}=0$. Then there is a price $t^*\ge0$ such that:
--
--   1. an equilibrium $x^*\in WE(t^*)$ exists;
--   2. $t^*$ maximizes the carbon revenue, i.e. for every price $t\ge0$, every $x\in WE(t)$ and every $x^*\in WE(t^*)$,
--   $$t\,G(x)\ \le\ t^*\,G(x^*).$$
--
--   The revenue curve $t\mapsto t\,G(x(t))$ is well defined because all equilibria at a price have the same total emission. It starts at $0$, is continuous, and vanishes beyond a finite threshold once all traffic uses clean routes. A revenue-maximizing price therefore exists, and above it raising the price only lowers revenue.
--
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Theorem 5.3, p. 35 of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36 (continuous emission curves); Theorem 5.3, p. 35 (high-price behaviour); Section 1.2, p. 8 (toll revenue)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A revenue-maximizing carbon price exists when every commodity has a clean route**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 6.2, p. 36, continuous emission curves of edge networks; Theorem 5.3,
pp. 33–35, high-price behaviour; toll revenue in Section 1.2, p. 8). Let `E` be a finite set of
edges, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, every edge a continuous strictly
increasing travel time `t_e` with `t_e(0) ≥ 0`, and `g_e ≥ 0` edge emission factors;
`τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` and `g_{i,p} = ∑_{e ∈ p} g_e`. If every commodity has a path
without emission, then there is a price `t* ≥ 0` with `WE(t*) ≠ ∅` that maximizes the carbon
revenue: `t G(x) ≤ t* G(x*)` for every price `t ≥ 0`, every `x ∈ WE(t)` and every `x* ∈ WE(t*)`. -/
theorem section_7_revenue_maximizing_price (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ht0 : ∀ e, 0 ≤ t e 0)
    (ge : E → ℝ) (hge : ∀ e, 0 ≤ ge e) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    (∀ i, ∃ p : N.P i, g0 ⟨i, p⟩ = 0) →
    ∃ ts : ℝ, 0 ≤ ts ∧ (N.WE1 τ g0 ts).Nonempty ∧
      ∀ l : ℝ, 0 ≤ l → ∀ x ∈ N.WE1 τ g0 l, ∀ xs ∈ N.WE1 τ g0 ts,
        l * N.G1 g0 x ≤ ts * N.G1 g0 xs := by sorry

end CarbonPricingTraffic
