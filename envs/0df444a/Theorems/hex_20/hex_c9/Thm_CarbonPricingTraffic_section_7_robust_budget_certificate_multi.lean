-- Prove2me | Theorems.hex_20.hex_c9.Thm_CarbonPricingTraffic_section_7_robust_budget_certificate_multi
-- name    : CarbonPricingTraffic.section_7_robust_budget_certificate_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:08:15.862491+00:00
-- url     : https://prove2.me/theorems/20c9d8de-1675-5740-a49a-d7cc45b7d39a
-- title:
--   Robust multi-pollutant budget certificate under model uncertainty
-- statement:
--   This is a robust certificate that a price vector implements a budget vector $B\in\mathbb R^J$ (Definition 2.2) when there are several pollutants and both the travel-time model and the emission factors are uncertain.
--
--   Let $\tau$ be the true travel-time function, $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). For each pollutant $j\in J$, let $g_j\in\mathbb R^P$ be its true constant per-unit emission factors and $G_j(z)=\sum_p g_{j,p}z_p$ its total emissions. A planner uses a nominal model in which:
--
--   1. $|\hat\tau_p(z)-\tau_p(z)|\le\varepsilon$ for every path $p$ and every feasible flow $z$;
--   2. $|\hat g_{j,p}-g_{j,p}|\le\eta_j$ for every pollutant $j$ and path $p$.
--
--   Let $D=\sum_i d_i$ be the total demand and let $\lambda\in\mathbb R^J_{\ge0}$ be a price vector. Suppose the nominal equilibrium $x\in\mathrm{WE}(\hat\tau+\sum_j\lambda_j\hat g_j)$ meets every budget with slack, i.e. $\hat G_j(x)=\sum_p\hat g_{j,p}x_p\le B_j-\delta_j$. If, for every $j$,
--   $$\eta_jD\le\delta_j\qquad\text{and}\qquad |P|\,\Big(\varepsilon+\sum_k\lambda_k\eta_k\Big)^2\|g_j\|^2\le\mu^2(\delta_j-\eta_jD)^2,$$
--   then every true equilibrium $y\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$ respects the budget vector:
--   $$G_j(y)\le B_j\qquad\text{for all }j\in J.$$
--
--   The total model error that perturbs path costs, $\varepsilon+\sum_k\lambda_k\eta_k$, is shared by all pollutants. Each pollutant's margin is then charged in proportion to the norm of its own factor vector.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules under uncertain travel-time and emission parameters); Definition 2.2, p. 9; Lemma 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A robust multi-pollutant implementation certificate** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It would be useful
to develop pricing rules that are robust to equilibrium selection and to uncertain travel-time and
emission parameters"; Definition 2.2, p. 9, a price vector implementing a budget vector `B ∈ ℝ^J`).
Let the true travel times `τ` be `μ`-strongly monotone on the feasible set (`μ > 0`) and let
`g_j` be the true constant emission factors of pollutant `j ∈ J`. A planner uses a nominal model with
`|τ̂_p(z) − τ_p(z)| ≤ ε` (every path, every feasible flow) and `|ĝ_{j,p} − g_{j,p}| ≤ η_j`. Let
`D = ∑_i d_i`, let `λ ∈ ℝ^J_{≥0}`, and let `x ∈ WE(τ̂ + ∑_j λ_j ĝ_j)` with estimated emissions
`Ĝ_j(x) ≤ B_j − δ_j` for all `j`. If for every `j`, `η_j D ≤ δ_j` and
`|P| (ε + ∑_k λ_k η_k)² ‖g_j‖² ≤ μ² (δ_j − η_j D)²`, then every true equilibrium
`y ∈ WE(τ + ∑_j λ_j g_j)` respects the budget vector: `G_j(y) ≤ B_j` for all `j`. -/
theorem section_7_robust_budget_certificate_multi (N : Inst) {J : Type} [Fintype J] (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g ghat : J → N.Path → ℝ) (price : J → ℝ) (hprice : ∀ j, 0 ≤ price j)
    (ε : ℝ) (η δ B : J → ℝ)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hη : ∀ j ip, |ghat j ip - g j ip| ≤ η j)
    (hslack : ∀ j, η j * ∑ i, N.d i ≤ δ j)
    (hmargin : ∀ j, (Fintype.card N.Path : ℝ) * (ε + ∑ k, price k * η k) ^ 2 *
      ∑ ip, g j ip ^ 2 ≤ μ ^ 2 * (δ j - η j * ∑ i, N.d i) ^ 2)
    (x : N.Flow) (hx : x ∈ N.WE τhat (Inst.constExt ghat) price)
    (hxB : ∀ j, Inst.totalExt (Inst.constExt ghat) j x ≤ B j - δ j) :
    ∀ y ∈ N.WE τ (Inst.constExt g) price, N.Respects (Inst.constExt g) B y := by sorry

end CarbonPricingTraffic
