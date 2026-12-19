-- Prove2me | Theorems.hex_41.hex_bb.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_global
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_global
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:34:46.094512+00:00
-- url     : https://prove2.me/theorems/41bbfa48-b720-5afb-b82e-7213bcf57bc2
-- title:
--   Trial-and-error pricing reaches a market equilibrium from any start
-- statement:
--   This result shows that trial-and-error pricing reaches a market equilibrium of the tradable credit scheme from every initial price.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant emission factors with total emissions $G(z)=\sum_pg_pz_p$, let $B$ be the number of credits, and for every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $\underline\lambda$ be the minimal price at which every equilibrium meets $B$, and let
--   $$\bar\lambda=\sup\Big(\{t\ge0:\exists y\in\mathrm{WE}(t),\ G(y)\ge B\}\cup\{0\}\Big).$$
--   By Lemma 5.6, the market equilibrium prices form the interval $[\underline\lambda,\bar\lambda]$.
--
--   Start at any price $\lambda_0=\Lambda\ge0$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha\big(G(x(\lambda_k))-B\big)\Big),\qquad\alpha>0,\quad\alpha\|g\|^2\le\mu.$$
--   Then $\lambda_k$ converges to a price $L$ with:
--
--   1. $\underline\lambda\le L\le\bar\lambda$;
--   2. $G(x(L))\le B$ and $L\,\big(B-G(x(L))\big)=0$, i.e. $(x(L),L)$ is a market equilibrium: credits are scarce only if they are used up.
--
--   More precisely, the prices rise monotonically to $\underline\lambda$ if $\Lambda\le\underline\lambda$, fall monotonically to $\bar\lambda$ if $\Lambda\ge\bar\lambda$, and stay at $\Lambda$ if $\underline\lambda<\Lambda<\bar\lambda$. So a regulator who only observes realized emissions reaches a market-clearing price from any starting point.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 5.6, p. 34 (market equilibrium price interval)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error pricing converges to a market equilibrium from any initial price**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40, robust pricing rules; Lemma 5.6, p. 34, the market equilibrium prices of a
tradable credit scheme `(B, g)` form the interval `[λ̲, λ̄]`). Let `τ` be `μ`-strongly monotone on
the feasible set (`μ > 0`), `g` constant emission factors, `xs t ∈ WE(τ + t g)` for `t ≥ 0`, `m = λ̲`
the minimal price at which every equilibrium meets `B`, and `λ̄` the least upper bound of
`{t ≥ 0 | ∃ y ∈ WE(t), G(y) ≥ B} ∪ {0}`. For any initial price `Λ ≥ 0`, the rule
`λ_{k+1} = max(0, λ_k + α (G(x(λ_k)) − B))` with `α > 0`, `α ‖g‖² ≤ μ` converges to a price
`L ∈ [λ̲, λ̄]` that, with the flow `x(L)`, is a market equilibrium: `G(x(L)) ≤ B` and
`L (B − G(x(L))) = 0`. Starting below `λ̲` it rises to `λ̲`, starting above `λ̄` it falls to `λ̄`, and
in between it does not move. -/
theorem section_7_trial_and_error_pricing_global (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (lam : ℕ → ℝ) (h0 : lam 0 = Λ)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    ∃ L : ℝ, Filter.Tendsto lam Filter.atTop (nhds L) ∧ m ≤ L ∧ L ≤ Mx ∧
      N.G1 g (xs L) ≤ B ∧ L * (B - N.G1 g (xs L)) = 0 := by sorry

end CarbonPricingTraffic
