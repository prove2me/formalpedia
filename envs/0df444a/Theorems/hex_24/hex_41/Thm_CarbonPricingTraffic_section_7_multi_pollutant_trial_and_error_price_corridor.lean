-- Prove2me | Theorems.hex_24.hex_41.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_price_corridor
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_price_corridor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:30.358782+00:00
-- url     : https://prove2.me/theorems/244199d4-2e2c-5d81-9206-6a6f32820165
-- title:
--   Multi-pollutant trial-and-error pricing inside a price corridor
-- statement:
--   Emissions trading systems for road transport, such as the EU's ETS-II mentioned in the source's introduction, often combine a budget with a price floor and a price ceiling. This result shows that decentralized trial-and-error pricing of several pollutants still converges when each price is kept inside such a corridor.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Each price is confined to a corridor $[\ell_j,h_j]$ with $0\le\ell_j$.
--
--   A **corridor equilibrium** is a pair $(\lambda^*,x^*)$ with $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$ and $\ell_j\le\lambda^*_j\le h_j$, such that:
--
--   1. if $\lambda^*_j>\ell_j$ (the price is above its floor), then $G_j(x^*)\ge B_j$;
--   2. if $\lambda^*_j<h_j$ (the price is below its ceiling), then $G_j(x^*)\le B_j$.
--
--   Thus the budget binds in the interior of the corridor, a slack budget is only possible at the floor, and an exceeded budget is only possible at the ceiling.
--
--   From any $\lambda_0\ge0$, the regulator updates
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha\,(G_j(x(\lambda_k))-B_j)\big)\Big).$$
--   Write $x_k=x(\lambda_k)$ and $C=\sum_j\|g_j\|^2$. Then:
--
--   1. for every $k$,
--   $$\|\lambda_{k+1}-\lambda^*\|^2\le\|\lambda_k-\lambda^*\|^2-\alpha(2\mu-\alpha C)\,\|x_k-x^*\|^2 ;$$
--   2. if $\alpha C<2\mu$, then $\|x_k-x^*\|^2\to0$.
--
--   Without a price floor ($\ell_j=0$) and with a ceiling that is never active, this reduces to the projected update of the plain credit market.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Multi-pollutant trial-and-error pricing inside a price corridor** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: several
pollutants and robust pricing rules; Section 1, p. 3, emissions trading for road transport (ETS-II);
Section 5.3, pp. 33–34, market equilibria of credit markets). Each price `λ_j` is confined to a
corridor `[lo_j, hi_j]` with `0 ≤ lo_j` (a price floor and a price ceiling), and the regulator updates
`λ_{k+1,j} = min(hi_j, max(lo_j, λ_{k,j} + α (G_j(x(λ_k)) − B_j)))`. Let `τ` be `μ`-strongly monotone
on the feasible set, and let `(λ*, x*)` be a corridor equilibrium: `x* ∈ WE(τ + Σ_j λ*_j g_j)`,
`lo ≤ λ* ≤ hi`, `G_j(x*) ≥ B_j` whenever `λ*_j` is above the floor, and `G_j(x*) ≤ B_j` whenever
`λ*_j` is below the ceiling. Then `‖λ_{k+1} − λ*‖² ≤ ‖λ_k − λ*‖² − α(2μ − αC)‖x_k − x*‖²` with
`C = Σ_j ‖g_j‖²`, and if `αC < 2μ` then `‖x(λ_k) − x*‖² → 0`. -/
theorem section_7_multi_pollutant_trial_and_error_price_corridor (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 -
      α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
