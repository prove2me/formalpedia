-- Prove2me | Theorems.hex_41.hex_88.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_noisy
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_noisy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:29.104063+00:00
-- url     : https://prove2.me/theorems/4188b844-3e16-5d9c-a9d2-93504b001d3f
-- title:
--   Trial-and-error carbon pricing with noisy emission measurements
-- statement:
--   This result makes trial-and-error carbon pricing robust to measurement error in the observed emissions.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant emission factors with total emissions $G(z)=\sum_pg_pz_p$, and for every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. In round $k$ the regulator charges $\lambda_k$ and observes the realized emissions only up to an error $\nu$:
--   $$|\mathrm{obs}_k-G(x(\lambda_k))|\le\nu.$$
--   It starts at $\lambda_0=0$ and updates
--   $$\lambda_{k+1}=\max\big(0,\ \lambda_k+\alpha(\mathrm{obs}_k-B)\big),\qquad\alpha>0,\quad\alpha\|g\|^2\le\mu.$$
--   Let $M$ be the minimal price that implements the tightened budget $B-\nu$. Then:
--
--   1. $0\le\lambda_k\le M$ for every $k$: the noisy rule never charges more than the price that is needed even in the worst case of the noise;
--   2. for every $n\ge0$, the average realized emission satisfies
--   $$\frac1{n+1}\sum_{k=0}^{n}G(x(\lambda_k))-B\le\nu+\frac{M}{\alpha\,(n+1)}.$$
--
--   So measurement noise of size $\nu$ costs at most $\nu$ in average budget compliance, and the extra violation vanishes at rate $O(1/n)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules under uncertain travel-time and emission parameters); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error carbon pricing with noisy emission measurements** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It
would be useful to develop pricing rules that are robust to ... uncertain travel-time and emission
parameters"; Lemma 4.1, p. 25). Let `τ` be `μ`-strongly monotone on the feasible set (`μ > 0`), `g`
constant emission factors, and `xs t ∈ WE(τ + t g)` for `t ≥ 0`. The regulator observes emissions
with error at most `ν`: `|obs_k − G(x(λ_k))| ≤ ν`. It updates `λ₀ = 0`,
`λ_{k+1} = max(0, λ_k + α (obs_k − B))`, with `α > 0`, `α ‖g‖² ≤ μ`. Let `M` be the minimal price
implementing the tightened budget `B − ν`. Then
1. `0 ≤ λ_k ≤ M` for all `k`: the prices never exceed `M`;
2. the average realized emission over the first `n + 1` rounds exceeds `B` by at most
   `ν + M / (α (n + 1))`. -/
theorem section_7_trial_and_error_pricing_noisy (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B ν α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (M : ℝ) (hM : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B - ν} M)
    (lam obs : ℕ → ℝ) (hobs : ∀ k, |obs k - N.G1 g (xs (lam k))| ≤ ν) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (obs k - B))) :
    (∀ k, 0 ≤ lam k ∧ lam k ≤ M) ∧
    ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), N.G1 g (xs (lam k))) / ((n : ℝ) + 1) - B ≤
      ν + M / (α * ((n : ℝ) + 1)) := by sorry

end CarbonPricingTraffic
