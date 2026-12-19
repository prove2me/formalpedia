-- Prove2me | Theorems.hex_1f.hex_6c.Thm_CarbonPricingTraffic_section_7_banking_no_borrowing
-- name    : CarbonPricingTraffic.section_7_banking_no_borrowing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:50:10.000264+00:00
-- url     : https://prove2.me/theorems/1f6c598e-41f1-527b-bbb6-620d4fe91954
-- title:
--   Banking without borrowing: cumulative caps, nonincreasing credit prices, efficiency
-- statement:
--   This theorem treats a credit market in which credits can be banked for later use but not borrowed from the future. It extends intertemporal banking with an aggregate cap, and it addresses the dynamic-traffic outlook of Section 7 and the dynamic credit schemes cited in Section 1.2.
--
--   Let the periods be $s=0,1,\dots,n-1$. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ with a convex potential $\Phi_s$ (Definition 4.1), and constant emission factors $g_s$, with $G_s(y)=\sum_qg_{s,q}y_q$. The cumulative allocation up to period $r$ is $A_r$. Banking without borrowing means that cumulative emissions may never exceed cumulative allocations:
--   $$\sum_{s\le r}G_s(y_s)\le A_r\qquad(r=0,\dots,n-1).$$
--   Let $\mu_r\ge0$ be multipliers of these constraints, and let period $s$ face the credit price
--   $$p_s=\sum_{r\ge s}\mu_r .$$
--   Suppose $x_s\in WE_s(p_s)$ for every $s$, the cumulative constraints hold for $x$, and complementary slackness holds:
--   $$\mu_r\Bigl(A_r-\sum_{s\le r}G_s(x_s)\Bigr)=0\qquad\text{for all }r.$$
--   Then:
--
--   1. **Prices fall over time:** $s\le s'$ implies $p_{s'}\le p_s$.
--   2. **Efficiency:** $(x_s)$ minimizes $\sum_s\Phi_s(y_s)$ over all feasible families $(y_s)$ that satisfy every cumulative constraint.
--
--   With unrestricted borrowing only the last constraint matters, and all prices coincide (the banking theorem). When a no-borrowing constraint binds at $r$, all periods up to $r$ pay the extra multiplier $\mu_r$, so credits are dearer early on and the price weakly decreases afterwards.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (dynamic credit schemes [41], [4]); Proposition 4.1, p. 18; Section 5.3, p. 33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Banking without borrowing: cumulative caps and nonincreasing credit prices** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7,
p. 40, dynamic traffic; Section 1.2, p. 8, dynamic credit schemes [41, 4]; market equilibria of
Section 5.3, p. 33). Periods `s = 0, …, n − 1` are static instances `N_s` whose travel times have
convex potentials `Φ_s`, with constant emission factors `g_s`. Credits may be banked but not
borrowed: cumulative emissions up to period `r` may not exceed the cumulative allocation `A_r`.
Let `μ_r ≥ 0` be multipliers of these constraints and let period `s` face the price
`p_s = ∑_{r ≥ s} μ_r`. If `x_s ∈ WE_s(p_s)` for every `s`, the cumulative constraints
`∑_{s ≤ r} G_s(x_s) ≤ A_r` hold and `μ_r (A_r − ∑_{s ≤ r} G_s(x_s)) = 0` for every `r`, then
1. the prices are nonincreasing over time: `s ≤ s'` implies `p_{s'} ≤ p_s`;
2. `(x_s)` minimizes `∑_s Φ_s(y_s)` over all feasible families satisfying every cumulative constraint
   `∑_{s ≤ r} G_s(y_s) ≤ A_r`. -/
theorem section_7_banking_no_borrowing {n : ℕ} (N : Fin n → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (Φ : ∀ s, (N s).Flow → ℝ)
    (hΦ : ∀ s, IsConvexPotential (N s).feasible (Φ s) (τ s)) (g0 : ∀ s, (N s).Path → ℝ)
    (A μ : Fin n → ℝ) (hμ : ∀ r, 0 ≤ μ r) (x : ∀ s, (N s).Flow)
    (hx : ∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) (∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r))
    (hA : ∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s) ≤ A r)
    (hcs : ∀ r, μ r * (A r - ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s)) = 0) :
    (∀ s s' : Fin n, s ≤ s' → ∑ r ∈ Finset.univ.filter (fun r => s' ≤ r), μ r ≤
      ∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r) ∧
    ∀ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) →
      (∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (y s) ≤ A r) →
      ∑ s, Φ s (x s) ≤ ∑ s, Φ s (y s) := by sorry

end CarbonPricingTraffic
