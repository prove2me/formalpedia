-- Prove2me | Theorems.hex_11.hex_a1.Thm_CarbonPricingTraffic_section_6_bpr_travel_time_error
-- name    : CarbonPricingTraffic.section_6_bpr_travel_time_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:57:33.111264+00:00
-- url     : https://prove2.me/theorems/11a1bee1-dc7b-569f-a8d7-e01d63157287
-- title:
--   Travel-time error of Frank–Wolfe approximate equilibria in BPR networks
-- statement:
--   Alongside total emissions, Section 6.2 plots total travel time as a function of the price. As for emissions, the curve is evaluated at Frank–Wolfe approximations of the equilibrium, stopped at a small relative gap (Section 6, p. 35), on networks with the BPR travel times of equation (15). This theorem bounds the resulting error in total travel time.
--
--   **Setting.** Let $E$ be a finite set of edges, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. Edge loads are $z_e=\sum_{(i,p):\,e\in p}z_{i,p}$. The BPR travel times are
--   $$\tau_e(z)=\alpha_e\Bigl(1+\beta_e\bigl(z/\gamma_e\bigr)^4\Bigr),\qquad \alpha_e,\beta_e\ge0,\ \gamma_e>0 .$$
--   Path costs are $c_{i,p}(z)=\sum_{e\in p}(\tau_e(z_e)+\theta_e)$, with constant edge charges $\theta_e$ such as a carbon price times emission factors. Let $0\le\kappa\le\alpha_e\beta_e/\gamma_e^4$ for every edge. Let $D=\sum_i d_i$ be the total demand,
--   $$T(z)=\sum_{e\in E}\tau_e(z_e)\,z_e$$
--   the total travel time, and
--   $$L_e=\alpha_e\Bigl(1+5\beta_e\bigl(D/\gamma_e\bigr)^4\Bigr).$$
--   The Frank–Wolfe gap of a feasible flow $x$ is $\mathrm{gap}(x)=\sum_{(i,p)}c_{i,p}(x)x_{i,p}-\sum_i d_i\min_p c_{i,p}(x)$.
--
--   **Statement.** If $x^*$ is a Wardrop equilibrium for $c$ and $x$ is any feasible flow, then
--   $$\kappa\,\bigl|T(x)-T(x^*)\bigr|^5\le\Bigl(\sum_{e\in E}L_e\Bigr)^5\mathrm{gap}(x).$$
--
--   Equivalently, when $\kappa>0$,
--   $$|T(x)-T(x^*)|\le\bigl(\sum_e L_e\bigr)\,\bigl(\mathrm{gap}(x)/\kappa\bigr)^{1/5}.$$
--   The constant $L_e$ is a Lipschitz constant of $z\mapsto\tau_e(z)z$ on the range $[0,D]$ of feasible edge loads. Together with the emission bound, this shows that both curves of the computational study are within a computable distance of their exact values whenever every edge is congestible.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35, eq. (15) and Frank-Wolfe relative-gap stopping rule; Section 6.2 total-travel-time curves (Figures 4-6)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Travel-time error of approximate equilibria in BPR networks** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35: BPR travel times
`τ_e(x_e) = α_e (1 + β_e (x_e/γ_e)^4)` (eq. (15)) and Frank–Wolfe terminated at a small relative gap;
the total-travel-time curves of Section 6.2 are evaluated at these approximate flows). Let path costs
be `c_{i,p}(z) = ∑_{e ∈ p} (τ_e(z_e) + θ_e)` with constant edge charges `θ_e`, where `α_e, β_e ≥ 0`,
`γ_e > 0`, and let `0 ≤ κ ≤ α_e β_e / γ_e^4` for every edge. Let `D = ∑_i d_i` be the total demand,
`T(z) = ∑_e τ_e(z_e) z_e` the total travel time and `L_e = α_e (1 + 5 β_e (D/γ_e)^4)`. If `x*` is a
Wardrop equilibrium and `x` is feasible, then `κ |T(x) − T(x*)|^5 ≤ (∑_e L_e)^5 · gap(x)`. -/
theorem section_6_bpr_travel_time_error (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α β γ θ : E → ℝ) (κ : ℝ)
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (hγ : ∀ e, 0 < γ e)
    (hκ : 0 ≤ κ) (hκe : ∀ e, κ ≤ α e * β e / γ e ^ 4)
    (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip),
      (α e * (1 + β e * (load z e / γ e) ^ 4) + θ e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    let T : N.Flow → ℝ := fun z => ∑ e, α e * (1 + β e * (load z e / γ e) ^ 4) * load z e
    let L : E → ℝ := fun e => α e * (1 + 5 * β e * ((∑ i, N.d i) / γ e) ^ 4)
    κ * |T x - T xs| ^ 5 ≤ (∑ e, L e) ^ 5 * gap := by sorry

end CarbonPricingTraffic
