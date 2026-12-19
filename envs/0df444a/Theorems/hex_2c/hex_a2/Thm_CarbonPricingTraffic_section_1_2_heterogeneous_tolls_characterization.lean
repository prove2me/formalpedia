-- Prove2me | Theorems.hex_2c.hex_a2.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_tolls_characterization
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_tolls_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:16:01.63036+00:00
-- url     : https://prove2.me/theorems/2ca23d33-21e2-5b52-9c99-c5d1db46f81f
-- title:
--   Tolls for heterogeneous users: which flows are enforceable
-- statement:
--   This theorem characterizes the flows that edge tolls can enforce when players differ in how much the toll matters to them. Section 1.2 of the paper attributes this characterization to Cole et al., Fleischer et al., Karakostas and Kolliopoulos, and Yang and Huang. Here it is derived from the paper's Theorem 3.1.
--
--   Let $E$ be a finite edge set and let commodity $i$ have *toll sensitivity* $\alpha_i>0$ (the reciprocal of its value of time). Under tolls $\theta\in\mathbb R^E_{\ge0}$, a player of commodity $i$ on path $p$ incurs
--   $$
--   \tau_{i,p}(x)+\alpha_i\sum_{e\in p}\theta_e .
--   $$
--   The travel times $\tau_{i,p}$ may be arbitrary, possibly nonseparable, functions of the path flow. Write $\ell_e(x)=\sum_{(i,p):\,e\in p}x_{i,p}$ for the (physical) load of edge $e$.
--
--   **Theorem.** A feasible flow $u$ is a Wardrop equilibrium for some nonnegative tolls if and only if, for every feasible flow $x$,
--   $$
--   \ell_e(x)\le\ell_e(u)\ \ \text{for all } e\in E\quad\Longrightarrow\quad\sum_{i,p}\frac{\tau_{i,p}(u)}{\alpha_i}\,u_{i,p}\le\sum_{i,p}\frac{\tau_{i,p}(u)}{\alpha_i}\,x_{i,p}.
--   $$
--
--   In words, $u$ is enforceable exactly when it minimizes the value-of-time-weighted travel time, with costs frozen at $u$, among all flows that load no edge more than $u$ does. The load constraints are unweighted, because the tolls act on physical traffic, while the objective is weighted by $1/\alpha_i$. This differs from the paper's own road-pricing reading of Theorem 3.1, where both the constraint and the cost carry the weight $\alpha_i$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Cole et al. [11], Fleischer et al. [21], Karakostas and Kolliopoulos [32], Yang and Huang [61]: characterization of enforceable flows for heterogeneous players), Section 1, p. 4 ("Road pricing"), and Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Enforceable flows for heterogeneous users** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: Cole et al.,
Fleischer et al., Karakostas and Kolliopoulos, and Yang and Huang "gave complete characterizations of
Wardrop equilibrium flows that can be implemented by edge-based prices, even when players have
heterogeneous preferences over travel times and pay prices"; derived from Theorem 3.1, p. 10).
Let `uses (i,p) e` say that path `p` of commodity `i` uses edge `e` and let `α_i > 0` be the
toll sensitivity of commodity `i`, so a player of commodity `i` on path `p` incurs
`τ_{i,p}(x) + α_i ∑_{e ∈ p} θ_e` under tolls `θ`. A feasible flow `u` is a Wardrop equilibrium for
some nonnegative tolls if and only if `u` minimizes `∑ (τ_{i,p}(u) / α_i) x_{i,p}` over all feasible
`x` whose (unweighted) edge loads do not exceed those of `u`. -/
theorem section_1_2_heterogeneous_tolls_characterization (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (τ : N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible,
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) →
      ∑ ip, τ u ip / α ip.1 * u ip ≤ ∑ ip, τ u ip / α ip.1 * x ip := by sorry

end CarbonPricingTraffic
