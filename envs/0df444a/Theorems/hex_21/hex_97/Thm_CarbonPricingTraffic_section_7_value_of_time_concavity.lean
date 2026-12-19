-- Prove2me | Theorems.hex_21.hex_97.Thm_CarbonPricingTraffic_section_7_value_of_time_concavity
-- name    : CarbonPricingTraffic.section_7_value_of_time_concavity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:52:23.955346+00:00
-- url     : https://prove2.me/theorems/219727ae-5dc7-591e-ac59-ce0e9e482c8f
-- title:
--   Equilibrium money cost of travel is concave in the value of time
-- statement:
--   This result shows how the money cost of travel in a carbon-priced equilibrium varies with the value of time. It continues the source's model of "heterogeneous populations of traffic participants who evaluate the trade-off between the time costs and the monetary costs differently" (Section 1) and its call to study distributional effects of pricing (Section 7).
--
--   **Setting.**
--
--   - Commodities $i \in I$ share a common finite set $R$ of routes.
--   - Route $r$ has travel time $T_r(x)$, which may depend on the whole flow, and emission $e_r$.
--   - Commodity $i$ has value of time $\alpha_i > 0$. Under a carbon price $\lambda$, its generalized cost of route $r$ is $T_r(x) + \lambda e_r/\alpha_i$ in time units and $\alpha_i T_r(x) + \lambda e_r$ in money units.
--
--   Let $x$ be a Wardrop equilibrium. Take three commodities with $\alpha_k < \alpha_j < \alpha_i$, and routes $r$, $s$, $t$ used by $i$, $j$, $k$ respectively. Their equilibrium money costs are
--
--   $$
--   M_i = \alpha_i T_r(x) + \lambda e_r,\qquad M_j = \alpha_j T_s(x) + \lambda e_s,\qquad M_k = \alpha_k T_t(x) + \lambda e_t .
--   $$
--
--   **Claim.**
--
--   1. The travel time of the middle commodity's route separates the two slopes:
--   $$
--   M_i - M_j \le (\alpha_i-\alpha_j)\, T_s(x), \qquad (\alpha_j-\alpha_k)\, T_s(x) \le M_j - M_k .
--   $$
--   2. The equilibrium money cost is concave in the value of time, in the discrete sense
--   $$
--   (M_i - M_j)(\alpha_j-\alpha_k) \;\le\; (M_j - M_k)(\alpha_i - \alpha_j),
--   $$
--   that is,
--   $$
--   \frac{M_i-M_j}{\alpha_i-\alpha_j}\le\frac{M_j-M_k}{\alpha_j-\alpha_k}.
--   $$
--
--   The claim holds at any price $\lambda$ and needs no sign condition on emissions or travel times. It is the equilibrium analogue of the envelope theorem: the money cost behaves like the lower envelope of the affine functions $\alpha \mapsto \alpha T_r + \lambda e_r$, and its slope is the travel time of the route chosen. Raising the value of time therefore raises the money cost of travel by less and less, at the rate given by the travel time of the routes chosen.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 (p. 4, heterogeneous populations evaluating time vs. money differently) and Section 7 (p. 40, distributional effects of pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The equilibrium money cost is concave in the value of time** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4: commodities
with the same origin and destination model "heterogeneous populations of traffic participants who
evaluate the trade-off between the time costs and the monetary costs differently"; Section 7,
p. 40, distributional effects of pricing). Commodities share a common set `R` of routes with
common travel times `T_r(x)` and emissions `e_r`; commodity `i` has value of time `α_i > 0`, so
its generalized cost of route `r` is `T_r(x) + λ e_r / α_i` in time units and
`M = α_i T_r(x) + λ e_r` in money units. Let `x` be a Wardrop equilibrium (any price `λ`), and let
`α_k < α_j < α_i` with routes `r`, `s`, `t` used by `i`, `j`, `k` respectively; write
`M_i = α_i T_r + λ e_r`, `M_j = α_j T_s + λ e_s`, `M_k = α_k T_t + λ e_t`. Then
1. `M_i − M_j ≤ (α_i − α_j) T_s` and `(α_j − α_k) T_s ≤ M_j − M_k`: the travel time of the
   middle commodity's route separates the two slopes;
2. (discrete concavity) `(M_i − M_j)(α_j − α_k) ≤ (M_j − M_k)(α_i − α_j)`, i.e. the slope of the
   equilibrium money cost between `α_j` and `α_i` is at most the slope between `α_k` and `α_j`. -/
theorem section_7_value_of_time_concavity {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ),
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      ∀ i j k : I, α k < α j → α j < α i → ∀ r s t : R,
        0 < x ⟨i, r⟩ → 0 < x ⟨j, s⟩ → 0 < x ⟨k, t⟩ →
        (α i * T x r + lam * e r) - (α j * T x s + lam * e s) ≤ (α i - α j) * T x s ∧
        (α j - α k) * T x s ≤ (α j * T x s + lam * e s) - (α k * T x t + lam * e t) ∧
        ((α i * T x r + lam * e r) - (α j * T x s + lam * e s)) * (α j - α k) ≤
          ((α j * T x s + lam * e s) - (α k * T x t + lam * e t)) * (α i - α j) := by sorry

end CarbonPricingTraffic
