-- Prove2me | Theorems.hex_00.hex_d0.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_ergodic_potential_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_ergodic_potential_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:45:42.736771+00:00
-- url     : https://prove2.me/theorems/00d07675-a6b9-53dd-bce5-b3c7afbf06e6
-- title:
--   Trial-and-error pricing: potential gap of the averaged flow
-- statement:
--   This result bounds the potential value of the time-averaged flow of multi-pollutant trial-and-error pricing above the potential value of the market equilibrium flow. It needs no strong monotonicity and no step-size condition.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with any constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},$$
--   and let $\bar x^n=\frac1n\sum_{k=0}^{n-1}x(\lambda^k)$ be the average of the first $n$ equilibrium flows. Then for every $n\ge1$,
--   $$n\,\bigl(\Phi(\bar x^n)-\Phi(x^*)\bigr)\ \le\ \frac{\|\lambda^0\|^2}{2\alpha}+\frac\alpha2\sum_{k=0}^{n-1}\bigl\|G(x(\lambda^k))-B\bigr\|^2 .$$
--
--   The benchmark $\Phi(x^*)$ is the optimal value of the Lagrangian dual of minimizing $\Phi$ over $F$ subject to $G_j\le B_j$ (strong duality at a market equilibrium). The bound therefore measures how far the averaged flow is from this optimum in the regulator's potential. Since feasible flows are bounded, the excess emissions $\|G(x(\lambda^k))-B\|^2$ are bounded by a constant $M$, and the bound becomes $\|\lambda^0\|^2/(2\alpha n)+\alpha M/2$. This is the classical primal-recovery estimate for subgradient methods: a step $\alpha\sim n^{-1/2}$ gives an $O(n^{-1/2})$ gap. Together with the $O(1/n)$ bound on the budget violation of $\bar x^n$, it shows that averaging recovers an approximately optimal, approximately budget-respecting flow.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The averaged flow is written coordinatewise as `(∑ k ∈ Finset.range n, xs (lam k) ip) / n`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Ergodic potential gap of multi-pollutant trial-and-error pricing: for every step `α > 0` and `n ≥ 1`, the averaged flow `x̄ⁿ = (1/n) ∑_{k<n} x(λᵏ)` satisfies `n (Φ(x̄ⁿ) − Φ(x*)) ≤ ‖λ⁰‖² / (2α) + (α/2) ∑_{k<n} ‖G(x(λᵏ)) − B‖²`, where `(λ*, x*)` is a market equilibrium (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 5.3, pp. 33-34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_ergodic_potential_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
      (n : ℝ) * (Φ xbar - Φ xstar) ≤ (∑ j, lam 0 j ^ 2) / (2 * α) +
        α / 2 * ∑ k ∈ Finset.range n, ∑ j,
          (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 := by sorry

end CarbonPricingTraffic
