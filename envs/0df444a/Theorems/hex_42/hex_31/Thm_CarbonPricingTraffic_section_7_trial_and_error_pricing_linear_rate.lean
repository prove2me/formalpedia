-- Prove2me | Theorems.hex_42.hex_31.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_linear_rate
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:38:12.565739+00:00
-- url     : https://prove2.me/theorems/42319020-0fc8-5445-94fa-a049c7c34df0
-- title:
--   Linear convergence of trial-and-error carbon pricing
-- statement:
--   This result gives linear (geometric) convergence for trial-and-error carbon pricing when emissions react strictly to the price.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant emission factors with total emissions $G(z)=\sum_pg_pz_p$, and for every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $m$ be the minimal price at which every equilibrium meets the budget $B$. Start from $\lambda_0=0$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha\big(G(x(\lambda_k))-B\big)\Big),\qquad\alpha>0,\quad\alpha\|g\|^2\le\mu.$$
--   Assume that below $m$ the emissions decrease at rate at least $\kappa$:
--   $$G(x(s))-G(x(t))\ge\kappa\,(t-s)\qquad\text{for }0\le s\le t\le m.$$
--   Then:
--
--   1. if $m>0$, then $0\le1-\alpha\kappa$;
--   2. for every $k\ge0$,
--   $$m-\lambda_k\le(1-\alpha\kappa)^k\,m.$$
--
--   In general only the $O(1/n)$ bound on the budget violation is available. When the emission curve has no flat stretch below the target price, the price converges geometrically instead, at a rate set by the ratio of the emission response $\kappa$ to the Lipschitz bound $\|g\|^2/\mu$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Linear convergence of trial-and-error pricing under a strict emission response**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40, robust pricing rules; Lemma 4.1, p. 25). In the setting of trial-and-error
pricing (`τ` `μ`-strongly monotone, constant factors `g`, `xs t ∈ WE(τ + t g)` for `t ≥ 0`, minimal
implementing price `m`, `λ₀ = 0`, `λ_{k+1} = max(0, λ_k + α (G(x(λ_k)) − B))`, `α > 0`,
`α ‖g‖² ≤ μ`), assume emissions respond to the price at rate at least `κ` below `m`:
`G(x(s)) − G(x(t)) ≥ κ (t − s)` for `0 ≤ s ≤ t ≤ m`. Then
1. if `m > 0`, the contraction factor is admissible: `0 ≤ 1 − α κ`;
2. the price gap shrinks geometrically: `m − λ_k ≤ (1 − α κ)^k m` for all `k`. -/
theorem section_7_trial_and_error_pricing_linear_rate (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (κ : ℝ)
    (hdec : ∀ s t, 0 ≤ s → s ≤ t → t ≤ m →
      κ * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t))
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    (0 < m → 0 ≤ 1 - α * κ) ∧ ∀ k : ℕ, m - lam k ≤ (1 - α * κ) ^ k * m := by sorry

end CarbonPricingTraffic
