-- Prove2me | Theorems.hex_03.hex_51.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_diminishing_scale_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_diminishing_scale_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:44:39.738819+00:00
-- url     : https://prove2.me/theorems/0351514f-b2fd-5f6e-948d-bd2d7eb76d01
-- title:
--   Horizon-free Lagrangian gap for corridor pricing with pollutant-specific diminishing steps
-- statement:
--   **Pollutant-specific step sizes.** This result gives an explicit, horizon-free rate for the Lagrangian gap of corridor-clamped trial-and-error pricing (Section 7) with the pollutant-specific diminishing steps $\alpha_kw_j=c\,w_j/\sqrt{k+1}$, where $w_j>0$ are fixed weights. The step-weighted average flow is $O(\log n/\sqrt n)$-optimal for the Lagrangian at the corridor equilibrium price. No strong monotonicity or step-size condition is needed.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Assume the weighted squared excess emissions are bounded, $\sum_jw_j(G_j(x(\lambda))-B_j)^2\le M$ for all $\lambda\ge0$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Let $c>0$ and run the corridor-clamped update with steps $c\,w_j/\sqrt{k+1}$ from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\Bigl\{\underline\lambda_j,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}\Bigr\}.$$
--   Write $\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j(G_j(y)-G_j(x^*))$ for the Lagrangian at the equilibrium price, normalized so that $\mathcal L(x^*)=\Phi(x^*)$. For $n\ge1$ let $\alpha_k=c/\sqrt{k+1}$, $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then
--   $$\mathcal L(\bar x^n)-\Phi(x^*)\ \le\ \frac{\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j+c^2M\,(1+\log n)}{2c\sqrt n}.$$
--
--   Each iterate satisfies $\mathcal L(x(\lambda^k))\ge\Phi(x^*)$, so this bounds the deviation of the averaged flow from Lagrangian optimality at every round, without knowing the horizon. The price error and the excess emissions are measured in the dual pair of weighted norms matched to the step sizes. With $w\equiv1$ this is the common-step result.
--
--   **Formalization Note.** Weighted norms are written as weighted sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`, and $\log$ is the natural logarithm `Real.log`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Corridor trial-and-error pricing with steps c w_j/√(k+1) has step-weighted average flows whose Lagrangian gap is at most (Σ_j (λ⁰_j − λ*_j)²/w_j + c² M (1 + log n)) / (2 c √n). -/
theorem section_7_price_corridor_separate_steps_diminishing_scale_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (c : ℝ) (hc : 0 < c)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
          Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j + c ^ 2 * M * (1 + Real.log n)) /
          (2 * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
