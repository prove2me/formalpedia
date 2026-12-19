-- Prove2me | Theorems.hex_18.hex_9b.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_tolls_system_optimum
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_tolls_system_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:17:40.760253+00:00
-- url     : https://prove2.me/theorems/189bd6a0-61a7-588d-a525-3740a1d46a02
-- title:
--   Tolls for heterogeneous users enforce the system-optimal edge loads
-- statement:
--   This is the theorem that *tolls for heterogeneous selfish users exist*, proved independently by Fleischer, Jain and Mahdian, by Karakostas and Kolliopoulos, and by Yang and Huang. It answers a question of Cole, Dodis and Roughgarden, and Section 1.2 of the paper cites these works as complete characterizations of flows implementable by edge prices for heterogeneous players. Here it is derived from the [characterization of enforceable flows](p2m:theorem/2ca23d33-21e2-5b52-9c99-c5d1db46f81f), which itself follows from the paper's Theorem 3.1.
--
--   **Setting.** There is a finite edge set $E$. The load of edge $e$ is $\ell_e(x)=\sum_{(i,p):\,e\in p}x_{i,p}$, and edge $e$ has travel-time function $t_e$. The travel time of path $p$ is separable, $\tau_{i,p}(x)=\sum_{e\in p}t_e(\ell_e(x))$. Commodity $i$ has toll sensitivity $\alpha_i>0$, so under tolls $\theta$ its players pay
--   $$
--   \sum_{e\in p}t_e(\ell_e(x))+\alpha_i\sum_{e\in p}\theta_e .
--   $$
--   Assume that $z\mapsto z\,t_e(z)$ is strictly increasing on $[0,\infty)$ for every edge (for example, $t_e$ positive and nondecreasing).
--
--   **Theorem.** Let $x^*$ be a system optimum, i.e. $x^*$ minimizes the total travel time $\sum_e\ell_e(x)\,t_e(\ell_e(x))$ over all feasible flows. Then there exist
--
--   1. a feasible flow $u$ with $\ell_e(u)=\ell_e(x^*)$ for every edge $e$, and
--   2. tolls $\theta\in\mathbb R^E_{\ge0}$,
--
--   such that $u$ is a Wardrop equilibrium for the tolled costs.
--
--   So even when travellers trade time against money at different rates, a single toll vector can make the system-optimal edge loads an equilibrium. The equilibrium flow $u$ may distribute the commodities over the paths differently from $x^*$, but it loads every edge exactly as the optimum does.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Cole et al. [11], Fleischer et al. [21], Karakostas and Kolliopoulos [32], Yang and Huang [61]); via Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Tolls for heterogeneous selfish users enforce the system-optimal loads** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8:
characterizations of flows implementable by edge prices "even when players have heterogeneous
preferences over travel times and pay prices", Cole et al., Fleischer et al., Karakostas and
Kolliopoulos, Yang and Huang). Separable travel times: path `p` of commodity `i` has travel time
`∑_{e ∈ p} t_e(ℓ_e(x))`, where `ℓ_e(x) = ∑_{(i,p) : e ∈ p} x_{i,p}`, and `z ↦ z t_e(z)` is strictly
increasing on `[0, ∞)`. Players of commodity `i` have toll sensitivity `α_i > 0`. If `x*` is a
system optimum (it minimizes `∑_e ℓ_e(x) t_e(ℓ_e(x))` over `F`), then there are a feasible flow `u`
with the same edge loads as `x*` and nonnegative tolls `θ` such that `u` is a Wardrop equilibrium
for the costs `∑_{e ∈ p} t_e(ℓ_e(x)) + α_i ∑_{e ∈ p} θ_e`. -/
theorem section_1_2_heterogeneous_tolls_system_optimum (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (t : E → ℝ → ℝ)
    (ht : ∀ e, StrictMonoOn (fun z => z * t e z) (Set.Ici 0))
    (xs : N.Flow) (hxs : xs ∈ N.feasible)
    (hSO : ∀ x ∈ N.feasible,
      ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ≤
        ∑ e, (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip) *
          t e (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip)) :
    ∃ u ∈ N.feasible,
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip =
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), xs ip) ∧
      ∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun x ip =>
          ∑ e ∈ Finset.univ.filter (uses ip),
              t e (∑ jq ∈ Finset.univ.filter (fun jq => uses jq e), x jq) +
            α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u := by sorry

end CarbonPricingTraffic
