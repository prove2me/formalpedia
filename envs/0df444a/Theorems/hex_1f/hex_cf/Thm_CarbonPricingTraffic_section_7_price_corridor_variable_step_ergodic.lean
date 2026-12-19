-- Prove2me | Theorems.hex_1f.hex_cf.Thm_CarbonPricingTraffic_section_7_price_corridor_variable_step_ergodic
-- name    : CarbonPricingTraffic.section_7_price_corridor_variable_step_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:29:06.057252+00:00
-- url     : https://prove2.me/theorems/1fcf9679-360d-5ab1-a439-84c35ed14806
-- title:
--   Weighted ergodic rate for variable-step corridor pricing
-- statement:
--   This result gives an explicit rate for the step-weighted average flow of multi-pollutant trial-and-error pricing with price floors and ceilings and variable step sizes. The rate is $O\bigl(1/\sum_{k<n}\alpha_k\bigr)$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Start from any $\lambda^0\ge0$, choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$, and run the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   For $n\ge1$, put $A_n=\sum_{k<n}\alpha_k$ and let
--   $$\bar x^n=\frac1{A_n}\sum_{k<n}\alpha_k\,x(\lambda^k)$$
--   be the step-weighted average flow. Then
--   $$A_n\,\mu\,\|\bar x^n-x^*\|^2\ \le\ \|\lambda^0-\lambda^*\|^2 .$$
--
--   In particular, $\bar x^n\to x^*$ whenever $\sum_k\alpha_k=\infty$, at rate $\|\bar x^n-x^*\|^2=O(1/A_n)$. For the classical choice $\alpha_k=\alpha_0/(k+1)$ this rate is $O(1/\log n)$.
--
--   **Formalization Note.** The weighted average is taken coordinatewise. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Variable-step clamped (price-corridor) pricing: the step-weighted average flow satisfies `Aₙ μ ‖x̄ₙ − x*‖² ≤ ‖λ₀ − λ*‖²` with `Aₙ = Σ_{k<n} α_k`. -/
theorem section_7_price_corridor_variable_step_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (n : ℕ) (hn : 0 < n) :
    let A := ∑ k ∈ Finset.range n, α k
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
    A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
