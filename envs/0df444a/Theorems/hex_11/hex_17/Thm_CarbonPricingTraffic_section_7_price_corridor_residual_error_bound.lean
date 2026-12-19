-- Prove2me | Theorems.hex_11.hex_17.Thm_CarbonPricingTraffic_section_7_price_corridor_residual_error_bound
-- name    : CarbonPricingTraffic.section_7_price_corridor_residual_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:10:11.221496+00:00
-- url     : https://prove2.me/theorems/1117b942-b62d-5ea1-8880-293ca9d0d083
-- title:
--   Corridor pricing: the one-step residual certifies the price error
-- statement:
--   This result shows that, for trial-and-error pricing inside a price corridor, the length of a single price update certifies the distance to the corridor equilibrium price when aggregate emissions respond strongly enough to prices. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Assume the emission response is strongly monotone in prices with modulus $\kappa$: for every $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\ \le\ -\kappa\,\|\lambda-\lambda^*\|^2 .$$
--   For a step $\alpha>0$, define the clamped trial-and-error map
--   $$P(\lambda)_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda_j+\alpha\bigl(G_j(x(\lambda))-B_j\bigr)\bigr\}\Bigr\},$$
--   and assume $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$. Then, with $q=\sqrt{1-\alpha\kappa}$, for every price vector $\lambda\ge0$,
--   $$(1-q)\,\|\lambda-\lambda^*\|\ \le\ \|\lambda-P(\lambda)\| .$$
--
--   The step length $\|\lambda-P(\lambda)\|$ is computable from the emissions observed at $\lambda$. When $\kappa>0$, it certifies $\|\lambda-\lambda^*\|\le\|\lambda-P(\lambda)\|/(1-q)$, which gives a stopping rule for corridor pricing.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The price $\lambda\ge0$ need not lie in the corridor.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- One-step residual certifies the price error for corridor pricing: under the hypotheses of the corridor linear rate, for every `λ ≥ 0`, `(1 − √(1 − α κ)) ‖λ − λ*‖ ≤ ‖λ − P(λ)‖` where `P(λ)_j = min(h_j, max(ℓ_j, λ_j + α (G_j(x(λ)) − B_j)))`. -/
theorem section_7_price_corridor_residual_error_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (l j - min (hi j) (max (lo j) (l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j)))) ^ 2) := by sorry

end CarbonPricingTraffic
