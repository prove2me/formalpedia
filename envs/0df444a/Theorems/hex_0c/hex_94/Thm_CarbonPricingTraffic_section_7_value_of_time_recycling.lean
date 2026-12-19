-- Prove2me | Theorems.hex_0c.hex_94.Thm_CarbonPricingTraffic_section_7_value_of_time_recycling
-- name    : CarbonPricingTraffic.section_7_value_of_time_recycling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:46:30.847021+00:00
-- url     : https://prove2.me/theorems/0c9487af-fc2d-5038-a7aa-8a014ba995a3
-- title:
--   Lump-sum recycling of carbon revenue transfers from high to low value of time
-- statement:
--   This result concerns the distributional effect of returning carbon revenue to travellers as an equal rebate per trip. The setting is the source's heterogeneous populations, "traffic participants who evaluate the trade-off between the time costs and the monetary costs differently" (Section 1), and it addresses the distributional questions raised in Section 7.
--
--   **Setting.**
--
--   - Commodities $i \in I$ have demands $d_i > 0$ and share a common finite set $R$ of routes.
--   - Route $r$ has travel time $T_r(x)$ and emission $e_r$.
--   - Commodity $i$ has value of time $\alpha_i > 0$, so its generalized cost of route $r$ under a carbon price $\lambda$ is $T_r(x) + \lambda e_r/\alpha_i$.
--
--   Let $\lambda > 0$ and let $x$ be a Wardrop equilibrium. Write
--
--   $$
--   E_i = \sum_{r\in R} e_r\, x_{i,r}, \qquad G = \sum_{i\in I} E_i, \qquad D = \sum_{i \in I} d_i .
--   $$
--
--   Here $E_i$ is the emission caused by commodity $i$, $G$ is the total emission and $D$ is the total number of trips. Commodity $i$ pays the carbon charge $\lambda E_i$. If the revenue $\lambda G$ is returned as an equal rebate per trip, commodity $i$ receives $\frac{d_i}{D}\lambda G$.
--
--   **Claim.**
--
--   1. If commodity $k$ has the strictly smallest value of time ($\alpha_k < \alpha_j$ for all $j \ne k$), it is a net recipient of the scheme:
--   $$
--   \lambda E_k \;\le\; \frac{d_k}{D}\,\lambda G .
--   $$
--   2. If commodity $i$ has the strictly largest value of time ($\alpha_j < \alpha_i$ for all $j \ne i$), it is a net payer:
--   $$
--   \frac{d_i}{D}\,\lambda G \;\le\; \lambda E_i .
--   $$
--
--   So lump-sum recycling of carbon revenue transfers money from travellers with a high value of time, who choose fast and polluting routes, to travellers with a low value of time, who choose slow and clean routes. This complements the result that a carbon price imposes its largest time-equivalent burden on travellers with a low value of time.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 (p. 4, heterogeneous populations evaluating time vs. money differently) and Section 7 (p. 40, distributional effects of pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Lump-sum recycling of carbon revenue redistributes from high to low value of time**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1, p. 4: commodities with the same origin and destination model
"heterogeneous populations of traffic participants who evaluate the trade-off between the time
costs and the monetary costs differently"; Section 7, p. 40, distributional effects of pricing).
Commodities `i` with demands `d_i > 0` share a common set `R` of routes with common travel times
`T_r(x)` and emissions `e_r`; commodity `i` has value of time `α_i > 0`, so its emission factor on
route `r` is `e_r / α_i`. Let `λ > 0` and let `x` be a Wardrop equilibrium. Write
`E_i = ∑_r e_r x_{i,r}` for the emission of commodity `i`, `G = ∑_i E_i`, and `D = ∑_i d_i`.
If the carbon revenue `λ G` is returned as an equal rebate per trip, commodity `i` receives
`(d_i / D) λ G` and pays `λ E_i`. Then
1. a commodity with the strictly smallest value of time is a net recipient:
   `λ E_k ≤ (d_k / D) λ G`;
2. a commodity with the strictly largest value of time is a net payer:
   `(d_i / D) λ G ≤ λ E_i`. -/
theorem section_7_value_of_time_recycling {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ), 0 < lam →
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      (∀ k : I, (∀ j : I, j ≠ k → α k < α j) →
        lam * ∑ s : R, e s * x ⟨k, s⟩ ≤
          d k / (∑ j : I, d j) * (lam * ∑ j : I, ∑ r : R, e r * x ⟨j, r⟩)) ∧
      (∀ i : I, (∀ j : I, j ≠ i → α j < α i) →
        d i / (∑ j : I, d j) * (lam * ∑ j : I, ∑ r : R, e r * x ⟨j, r⟩) ≤
          lam * ∑ r : R, e r * x ⟨i, r⟩) := by sorry

end CarbonPricingTraffic
