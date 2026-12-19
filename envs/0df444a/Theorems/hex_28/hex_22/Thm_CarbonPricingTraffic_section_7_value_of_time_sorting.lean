-- Prove2me | Theorems.hex_28.hex_22.Thm_CarbonPricingTraffic_section_7_value_of_time_sorting
-- name    : CarbonPricingTraffic.section_7_value_of_time_sorting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:39:28.669311+00:00
-- url     : https://prove2.me/theorems/2822cdb6-789a-58b1-824e-d03647f15108
-- title:
--   Value-of-time sorting under a carbon price: time-rich users drive faster and pollute more
-- statement:
--   Section 1 of the paper (p. 4) notes that commodities with the same origin and destination can model "heterogeneous populations of traffic participants who evaluate the trade-off between the time costs and the monetary costs differently". Section 7 names distributional effects of pricing as a natural next step. This theorem shows how a carbon price sorts such populations: those who value time more take faster and dirtier routes, and emit more per trip.
--
--   Several commodities $i$ with demands $d_i>0$ share a common finite set $R$ of routes. Route $r$ has travel time $T_r(x)$, which may depend on the whole flow and is the same for all commodities, and emits $e_r$ per unit of flow. Commodity $i$ has value of time $\alpha_i>0$, so a carbon charge of $\lambda e_r$ money units costs it $\lambda e_r/\alpha_i$ time units. Its priced cost on route $r$ is
--
--   $$
--   T_r(x)+\lambda\,\frac{e_r}{\alpha_i}.
--   $$
--
--   Let $\lambda>0$, let $x$ be a Wardrop equilibrium, and let $\alpha_k<\alpha_i$ (commodity $i$ values time more). Then:
--
--   1. **Sorting.** For every route $r$ used by $i$ and every route $s$ used by $k$,
--
--   $$
--   T_r(x)\le T_s(x)\qquad\text{and}\qquad e_s\le e_r .
--   $$
--
--   2. **Emissions per trip.** The average emission per trip of $i$ is at least that of $k$:
--
--   $$
--   \frac{1}{d_i}\sum_r e_r\,x_{i,r}\ \ge\ \frac{1}{d_k}\sum_s e_s\,x_{k,s}.
--   $$
--
--   So a uniform carbon price is paid disproportionately by users with a low value of time, who switch to slower, cleaner routes, while users who value time highly keep driving fast and polluting.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 (heterogeneous populations with different time-money trade-offs); Section 7 (Conclusion), p. 40 (distributional effects)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Value-of-time sorting under a carbon price** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4: commodities with the
same origin and destination model "heterogeneous populations of traffic participants who evaluate
the trade-off between the time costs and the monetary costs differently"; Section 7, p. 40,
distributional effects of pricing). Commodities `i` share a common set `R` of routes with common
travel times `T_r(x)` and emissions `e_r`; commodity `i` converts money into time at the rate
`1/α_i` (`α_i > 0`, its value of time), so its emission factor on route `r` is `e_r / α_i`.
At a carbon price `λ > 0`, in every Wardrop equilibrium, if commodity `i` values time more than
commodity `k` (`α_k < α_i`), then
1. every route used by `i` is at least as fast and at least as polluting as every route used by
   `k`: `T_r(x) ≤ T_s(x)` and `e_s ≤ e_r`;
2. the average emission per trip of `i` is at least that of `k`:
   `d_k ∑_r e_r x_{i,r} ≥ d_i ∑_s e_s x_{k,s}`. -/
theorem section_7_value_of_time_sorting {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ), 0 < lam →
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      ∀ i k : I, α k < α i →
        (∀ r s : R, 0 < x ⟨i, r⟩ → 0 < x ⟨k, s⟩ → T x r ≤ T x s ∧ e s ≤ e r) ∧
        d i * ∑ s : R, e s * x ⟨k, s⟩ ≤ d k * ∑ r : R, e r * x ⟨i, r⟩ := by sorry

end CarbonPricingTraffic
