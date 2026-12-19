-- Prove2me | Theorems.hex_43.hex_e6.Thm_CarbonPricingTraffic_section_7_revenue_convergence_of_price_convergence
-- name    : CarbonPricingTraffic.section_7_revenue_convergence_of_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:30:49.203771+00:00
-- url     : https://prove2.me/theorems/43e6f11f-538f-5132-a801-ad4641504f27
-- title:
--   Price convergence implies revenue convergence: Σ_j λ_kj G_j(x_k) → Σ_j λ*_j G_j(x*) (= Σ_j λ*_j B_j under complementary slackness)
-- statement:
--   **Convergence of prices implies convergence of the regulator's revenue; under complementary slackness the limit is the cap-based revenue $\sum_j\lambda^*_jB_j$.**
--
--   Consider a traffic network with path flows $x\in\mathbb R^{\mathcal P}$ and a $\mu$-strongly monotone latency map $\tau$ on the feasible flows ($\mu>0$). There are $J$ externalities with constant factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$ and caps $B_j$. When the price vector $\lambda$ is charged and the flow is $x$, the regulator collects the revenue
--   $$R(\lambda,x)=\sum_j\lambda_j\,G_j(x).$$
--
--   Let $x^*$ be a Wardrop equilibrium of the priced game at prices $\lambda^*$, and let $(\lambda^k)$ be any sequence of price vectors with Wardrop equilibria $x^k$ for $\lambda^k$. If $\lambda^k\to\lambda^*$, then:
--
--   1. the revenue converges: $R(\lambda^k,x^k)\to\sum_j\lambda^*_jG_j(x^*)$;
--   2. if moreover complementary slackness holds at the limit, $\lambda^*_j\bigl(B_j-G_j(x^*)\bigr)=0$ for every $j$, then
--   $$R(\lambda^k,x^k)\to\sum_j\lambda^*_jB_j .$$
--
--   Every convergent pricing scheme (noisy, delayed, variable-step, with implementation errors) therefore also delivers a predictable revenue stream: in the limit, the regulator collects exactly the value of the caps at the equilibrium prices. For price corridors the limit $\sum_j\lambda^*_jG_j(x^*)$ may differ from $\sum_j\lambda^*_jB_j$ for pollutants whose price sits at the floor or the ceiling.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g0`. No sign condition on the prices is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a μ-strongly monotone latency map and constant externality factors: if x_k is a Wardrop equilibrium at prices λ_k, x* one at λ*, and λ_k → λ*, then the revenue Σ_j λ_kj G_j(x_k) converges to Σ_j λ*_j G_j(x*); if moreover λ*_j (B_j − G_j(x*)) = 0 for all j, the limit is Σ_j λ*_j B_j. -/
theorem section_7_revenue_convergence_of_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (lam : ℕ → J → ℝ) (x : ℕ → N.Flow) (hx : ∀ k, x k ∈ N.WE τ (Inst.constExt g0) (lam k))
    (hlam : Filter.Tendsto lam Filter.atTop (nhds ls)) :
    Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g0) j (x k)) Filter.atTop
      (nhds (∑ j, ls j * Inst.totalExt (Inst.constExt g0) j xstar)) ∧
    ((∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g0) j xstar) = 0) →
      Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g0) j (x k)) Filter.atTop
        (nhds (∑ j, ls j * B j))) := by sorry

end CarbonPricingTraffic
