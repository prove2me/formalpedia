-- Prove2me | Theorems.hex_30.hex_5e.Thm_CarbonPricingTraffic_section_7_trial_and_error_step_size_needed
-- name    : CarbonPricingTraffic.section_7_trial_and_error_step_size_needed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:21:28.671127+00:00
-- url     : https://prove2.me/theorems/305e87b7-722d-5d52-92b9-8ecd51327d08
-- title:
--   Trial-and-error pricing overshoots with too large a step
-- statement:
--   This example shows that trial-and-error carbon pricing needs a step-size restriction.
--
--   Consider one commodity with demand $1$ and two parallel paths with travel times $\tau_p(x)=x_p$. Then $\tau$ is $1$-strongly monotone:
--   $$\sum_p(x_p-y_p)^2\le\sum_p(\tau_p(x)-\tau_p(y))(x_p-y_p).$$
--   Only path $0$ emits, with $g=(1,0)$, so $\|g\|^2=1$ and $G(x)=x_0$. The budget is $B=1/4$. Then:
--
--   1. $\tau$ is $1$-strongly monotone and $\|g\|^2=1$;
--   2. the minimal price implementing $B$ is $m=1/2$: at every price $t\in[0,1)$ the unique equilibrium puts $(1-t)/2$ on path $0$;
--   3. for every step size $\alpha>2$, the first trial-and-error update from $\lambda_0=0$,
--   $$\lambda_1=\max\Big(0,\ \lambda_0+\alpha\big(G(x_0)-B\big)\Big),\qquad x_0\in\mathrm{WE}(\tau),$$
--   overshoots the minimal price: $\lambda_1=\alpha/4>1/2=m$.
--
--   So the guarantee that trial-and-error prices rise monotonically to $m$ without overshooting needs a bound on the step of the form $\alpha\|g\|^2\le c\,\mu$. Overshooting charges road users more than necessary to meet the budget.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Definition 2.2, p. 9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A step-size condition is needed for trial-and-error pricing** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, robust pricing
rules; Definition 2.2, p. 9, implementing a budget). One commodity with demand `1` and two parallel
paths with travel times `τ_p(x) = x_p` (so `τ` is `1`-strongly monotone); only path `0` emits,
`g = (1, 0)` (so `‖g‖² = 1`); budget `B = 1/4`. Then
1. `τ` is `1`-strongly monotone and `‖g‖² = 1`;
2. the minimal price implementing `B` is `m = 1/2`;
3. for every step `α > 2` the first trial-and-error update from `λ₀ = 0`,
   `λ₁ = max(0, λ₀ + α (G(x₀) − B))` with `x₀ ∈ WE(τ)`, overshoots: `λ₁ > m`.
So the monotone, non-overshooting convergence of trial-and-error pricing fails without a bound of
the form `α ‖g‖² ≤ c μ`. -/
theorem section_7_trial_and_error_step_size_needed :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      1 * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    ∑ ip, g ip ^ 2 = 1 ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ 1 / 4} (1 / 2) ∧
    ∀ α : ℝ, 2 < α → ∀ x0 ∈ N.WE1 τ g 0, 1 / 2 < max 0 (0 + α * (N.G1 g x0 - 1 / 4)) := by sorry

end CarbonPricingTraffic
