-- Prove2me | Theorems.hex_1c.hex_b7.Thm_CarbonPricingTraffic_section_6_2_affine_carbon_poa
-- name    : CarbonPricingTraffic.section_6_2_affine_carbon_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:11:34.941481+00:00
-- url     : https://prove2.me/theorems/1cb75d74-3337-5bf4-a7da-30f042fd76e0
-- title:
--   Affine networks: a carbon price at the social cost of carbon is within $4/3$ of the optimum
-- statement:
--   Let $E$ be a finite set of edges. Every edge $e$ has an affine travel time $t_e(z)=a_ez+b_e$ with $a_e,b_e\ge0$, and a constant emission factor $g_e\ge0$ (e.g. its length, as in the computational study). A path $p$ of commodity $i$ has travel time and emission
--   $$\tau_{i,p}(x)=\sum_{e\in p}\bigl(a_ex_e+b_e\bigr),\qquad g_{i,p}=\sum_{e\in p}g_e,$$
--   where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$ is the load of edge $e$. Let the carbon price equal the social cost of carbon $\sigma\ge0$, and consider the carbon-inclusive social cost
--   $$S(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}+\sigma\sum_{i,p}g_{i,p}\,x_{i,p}.$$
--   Then every Wardrop equilibrium $x\in\mathrm{WE}(\sigma)$ satisfies
--   $$S(x)\le\tfrac43\,S(y)\qquad\text{for every feasible flow }y.$$
--
--   Pricing emissions at their social cost, with no congestion tolls, thus loses at most a third of the optimal carbon-inclusive social cost in affine networks. This matches the Roughgarden–Tardos bound recalled after Definition 3.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14 (Roughgarden-Tardos 4/3 bound for affine functions after Definition 3.1); carbon pricing with edge emission factors, Section 1, p. 4 and Section 6.2, p. 36

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine networks: a carbon price at the social cost of carbon is within `4/3` of the
carbon-inclusive optimum** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, p. 14: the Roughgarden–Tardos bound `4/3` for affine functions after
Definition 3.1, applied to the carbon-pricing setting of Section 1, p. 4, and Section 6.2, p. 36,
where each edge carries a constant emission factor `g_e`). Let `E` be a finite set of edges,
`uses (i,p) e` say that path `p` of commodity `i` uses edge `e`, let every edge have an affine
travel time `t_e(z) = a_e z + b_e` with `a_e, b_e ≥ 0` and an emission factor `g_e ≥ 0`, and let
the carbon price be `σ ≥ 0`. With edge loads `x_e = ∑_{(i,p) uses e} x_{i,p}`, path travel times
`τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` and path emissions `g_{i,p} = ∑_{e ∈ p} g_e`, every Wardrop
equilibrium `x ∈ WE(σ)` satisfies `⟨τ(x), x⟩ + σ G(x) ≤ 4/3 (⟨τ(y), y⟩ + σ G(y))` for every
feasible `y`. -/
theorem section_6_2_affine_carbon_poa (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (a b ge : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) (hge : ∀ e, 0 ≤ ge e) (σ : ℝ) (hσ : 0 ≤ σ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), (a e * load x e + b e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ ip, τ x ip * x ip + σ * N.G1 g0 x ≤ 4 / 3 * (∑ ip, τ y ip * y ip + σ * N.G1 g0 y) := by sorry

end CarbonPricingTraffic
