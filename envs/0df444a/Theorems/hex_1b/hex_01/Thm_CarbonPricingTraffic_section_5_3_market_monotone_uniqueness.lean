-- Prove2me | Theorems.hex_1b.hex_01.Thm_CarbonPricingTraffic_section_5_3_market_monotone_uniqueness
-- name    : CarbonPricingTraffic.section_5_3_market_monotone_uniqueness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:19:30.573602+00:00
-- url     : https://prove2.me/theorems/1b01b6f6-30f6-5cb0-aa15-a0c507918201
-- title:
--   Market equilibria for monotone travel times: unique flow, interchangeable slackness
-- statement:
--   Consider a tradable credit scheme with constant externality factors $g^0_j$ and budget $B\in\mathbb R^J$. A **market equilibrium** is a pair $(\lambda,x)$ with $\lambda\in\mathbb R^J_{\ge0}$ and $x\in\mathrm{WE}(\lambda)$ such that, for every class $j$,
--   $$G_j(x)\le B_j\qquad\text{and}\qquad\lambda_j\big(G_j(x)-B_j\big)=0 .$$
--   Assume the travel times are **monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad\text{for all }x,y\in F,$$
--   possibly asymmetric and without a potential. Let $(\lambda^1,x_1)$ and $(\lambda^2,x_2)$ be two market equilibria for the same budget $B$. Then:
--
--   1. $\langle\tau(x_1)-\tau(x_2),\,x_1-x_2\rangle=0$;
--   2. complementary slackness is interchangeable: $\lambda^2_j\big(G_j(x_1)-B_j\big)=0$ and $\lambda^1_j\big(G_j(x_2)-B_j\big)=0$ for every class $j$;
--   3. if $\tau$ is **strictly** monotone on $F$, then $x_1=x_2$, so all market equilibria share one and the same flow.
--
--   Section 5.3 notes, after Yang and Wang, that the market equilibrium *price* need not be unique. This result complements that remark: under strictly monotone travel times the market equilibrium *flow* is unique, and any two equilibrium prices are complementary to every equilibrium flow.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33-34 (definition of market equilibrium; 'the market equilibrium price may not be unique'), generalized to several classes and monotone travel times; Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Market equilibria for monotone travel times: complementary slackness is interchangeable and
the flow is unique under strict monotonicity** (Section 5.3, pp. 33–34, of Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: market equilibria of a
tradable credit scheme `(B, g)`, i.e. prices `λ ≥ 0` and flows `x ∈ WE(λ)` with `G(x) ≤ B` and
`λ_j (G_j(x) − B_j) = 0`; here for several classes and monotone, possibly asymmetric, travel
times). Let `τ` be monotone on `F`, the externalities be constant, and let `(λ¹, x₁)` and
`(λ², x₂)` be two market equilibria for the budget `B`. Then:
1. `⟨τ(x₁) − τ(x₂), x₁ − x₂⟩ = 0`;
2. complementary slackness is interchangeable: `λ²_j (G_j(x₁) − B_j) = 0` and
   `λ¹_j (G_j(x₂) − B_j) = 0` for every class `j`;
3. if `τ` is strictly monotone on `F`, then `x₁ = x₂`: all market equilibria share the same flow. -/
theorem section_5_3_market_monotone_uniqueness (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hl₁ : ∀ j, 0 ≤ l₁ j) (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁)
    (hB₁ : N.Respects (Inst.constExt g0) B x₁)
    (hc₁ : ∀ j, l₁ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0)
    (hl₂ : ∀ j, 0 ≤ l₂ j) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂)
    (hB₂ : N.Respects (Inst.constExt g0) B x₂)
    (hc₂ : ∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₂ - B j) = 0) :
    ∑ ip, (τ x₁ ip - τ x₂ ip) * (x₁ ip - x₂ ip) = 0 ∧
    (∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0) ∧
    (∀ j, l₁ j * (Inst.totalExt (Inst.constExt g0) j x₂ - B j) = 0) ∧
    ((∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
        0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) → x₁ = x₂) := by sorry

end CarbonPricingTraffic
