-- Prove2me | Theorems.hex_19.hex_90.Thm_CarbonPricingTraffic_section_7_price_corridor_emissions_budget_lipschitz
-- name    : CarbonPricingTraffic.section_7_price_corridor_emissions_budget_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:47:55.731853+00:00
-- url     : https://prove2.me/theorems/1990a9d2-a9a7-5648-bd4a-7ae62f7fdc02
-- title:
--   Corridor emissions move at most one-for-one with the budget
-- statement:
--   This result shows that, in a single-pollutant credit market with a price floor and ceiling, equilibrium emissions respond to the budget at most one-for-one and in the same direction.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$, total emissions $G(z)=\sum_pg_pz_p$, and a price corridor $[\ell,h]$. Assume Wardrop equilibria exist at the floor and ceiling prices: $x^\ell\in\mathrm{WE}(\tau+\ell g)$ and $x^h\in\mathrm{WE}(\tau+hg)$.
--
--   For $k=1,2$, let $(\lambda^k,x^k)$ be a corridor equilibrium for the budget $B^k$:
--
--   1. $\ell\le\lambda^k\le h$ and $x^k\in\mathrm{WE}(\tau+\lambda^kg)$;
--   2. $G(x^k)\ge B^k$ if $\lambda^k>\ell$;
--   3. $G(x^k)\le B^k$ if $\lambda^k<h$.
--
--   Then
--   $$\bigl|G(x^2)-G(x^1)\bigr|\ \le\ \bigl|B^2-B^1\bigr|,$$
--   and $B^1\le B^2$ implies $G(x^1)\le G(x^2)$.
--
--   A revision of the cap by $\Delta$ credits therefore changes equilibrium emissions by at most $\Delta$, whether the budget binds or one of the corridor bounds does. Without a corridor and with a binding budget, emissions equal the budget, so the bound is attained.
--
--   **Formalization Note.** The Wardrop sets are `N.WE1 τ g t` and emissions are `N.G1 g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single-pollutant price corridor: corridor-equilibrium emissions are 1-Lipschitz and nondecreasing in the budget, `|G(x₂) − G(x₁)| ≤ |B₂ − B₁|`. -/
theorem section_7_price_corridor_emissions_budget_lipschitz (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (lo hi B₁ B₂ : ℝ) (xlo xhi : N.Flow)
    (hxlo : xlo ∈ N.WE1 τ g lo) (hxhi : xhi ∈ N.WE1 τ g hi)
    (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow)
    (h₁ : lo ≤ l₁ ∧ l₁ ≤ hi) (hx₁ : x₁ ∈ N.WE1 τ g l₁)
    (hup₁ : lo < l₁ → B₁ ≤ N.G1 g x₁) (hdown₁ : l₁ < hi → N.G1 g x₁ ≤ B₁)
    (h₂ : lo ≤ l₂ ∧ l₂ ≤ hi) (hx₂ : x₂ ∈ N.WE1 τ g l₂)
    (hup₂ : lo < l₂ → B₂ ≤ N.G1 g x₂) (hdown₂ : l₂ < hi → N.G1 g x₂ ≤ B₂) :
    |N.G1 g x₂ - N.G1 g x₁| ≤ |B₂ - B₁| ∧ (B₁ ≤ B₂ → N.G1 g x₁ ≤ N.G1 g x₂) := by sorry

end CarbonPricingTraffic
