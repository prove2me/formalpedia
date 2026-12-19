-- Prove2me | Theorems.hex_0c.hex_45.Thm_CarbonPricingTraffic_section_7_price_corridor_nonbinding_ceiling
-- name    : CarbonPricingTraffic.section_7_price_corridor_nonbinding_ceiling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:45:06.60882+00:00
-- url     : https://prove2.me/theorems/0c4598f8-fa34-5db4-b4c6-e61ff0c5bca9
-- title:
--   A price ceiling above a market price never binds
-- statement:
--   This result is the traffic-market version of the exact-penalty threshold: a price ceiling that is at least as high as some market-equilibrium price never binds, and the capped market reproduces the plain credit market.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Let $(\lambda^*,x^*)$ be a market equilibrium of the credit scheme:
--   $$\lambda^*\ge0,\qquad x^*\in\mathrm{WE}\Big(\tau+\sum_j\lambda^*_jg_j\Big),\qquad G_j(x^*)\le B_j,\qquad \lambda^*_j\big(G_j(x^*)-B_j\big)=0 .$$
--   Let the price ceilings satisfy $h_j\ge\lambda^*_j$ for all $j$, and let $(\lambda,x)$ be any corridor equilibrium for the corridors $[0,h_j]$. That is, $0\le\lambda\le h$, $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$, $G_j(x)\ge B_j$ whenever $\lambda_j>0$, and $G_j(x)\le B_j$ whenever $\lambda_j<h_j$. Then:
--
--   1. $x=x^*$;
--   2. $G_j(x)\le B_j$ for all $j$;
--   3. $\lambda_j\big(G_j(x)-B_j\big)=0$ for all $j$.
--
--   So $(\lambda,x)$ is itself a market equilibrium of the uncapped credit scheme.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Lemma 4.1, p. 25; Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A price ceiling at or above a market equilibrium price never binds: corridor equilibria with
zero floor are market equilibria** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, market equilibria of tradable credit
schemes; Lemma 4.1, p. 25; Section 1, p. 3, ETS-II). Let `τ` be `μ`-strongly monotone on the feasible
set, `g_j` constant emission factors with budgets `B_j`, and `(λ*, x*)` a market equilibrium
(`λ* ≥ 0`, `x* ∈ WE(λ*)`, `G_j(x*) ≤ B_j`, `λ*_j (G_j(x*) − B_j) = 0`). If the ceilings satisfy
`hi ≥ λ*`, then every corridor equilibrium `(λ, x)` for the corridor `[0, hi]` has `x = x*`,
respects all budgets, and satisfies complementary slackness, i.e. is itself a market
equilibrium. -/
theorem section_7_price_corridor_nonbinding_ceiling (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B hi : J → ℝ)
    (ls : J → ℝ) (xstar : N.Flow) (hls : ∀ j, 0 ≤ ls j)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) = 0)
    (hhi : ∀ j, ls j ≤ hi j)
    (l : J → ℝ) (x : N.Flow) (hl : ∀ j, 0 ≤ l j ∧ l j ≤ hi j)
    (hx : x ∈ N.WE τ (Inst.constExt g) l)
    (hup : ∀ j, 0 < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x)
    (hdown : ∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) :
    x = xstar ∧ (∀ j, Inst.totalExt (Inst.constExt g) j x ≤ B j) ∧
      ∀ j, l j * (Inst.totalExt (Inst.constExt g) j x - B j) = 0 := by sorry

end CarbonPricingTraffic
