-- Prove2me | Theorems.hex_2f.hex_a9.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_from_floor
-- name    : CarbonPricingTraffic.section_7_price_corridor_trial_and_error_from_floor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:53:51.327392+00:00
-- url     : https://prove2.me/theorems/2fa91c46-7443-54fd-9da5-ea75fcf1fb03
-- title:
--   Corridor trial-and-error pricing from the floor rises to the clamped minimal price
-- statement:
--   This result describes the price path of a regulator who adjusts a single carbon price by trial and error inside a price corridor, starting from the floor price.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$, and let $B$ be a budget. For every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$, and let $m$ be the minimal price implementing $B$. For a corridor $0\le\ell\le h$, start at the floor $\lambda_0=\ell$ and update
--   $$\lambda_{k+1}=\min\Big(h,\ \max\big(\ell,\ \lambda_k+\alpha(G(x(\lambda_k))-B)\big)\Big),\qquad\alpha>0,\ \ \alpha\|g\|^2\le\mu .$$
--   Let $\lambda_c=\min(h,\max(\ell,m))$ be the corridor equilibrium price. Then:
--
--   1. the prices $(\lambda_k)$ are nondecreasing;
--   2. $\ell\le\lambda_k\le\lambda_c$ for all $k$, so the price never overshoots;
--   3. $\lambda_k\to\lambda_c$.
--
--   If the floor already implements the budget ($m\le\ell$), the price stays at the floor. Otherwise it rises to $m$, or to the ceiling if $m>h$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 4.1 and Remark 4.1, p. 25 (monotonicity and minimal price); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error pricing inside a corridor, started at the price floor, rises monotonically to
the clamped minimal price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Section 7, p. 40, robust pricing rules; Lemma 4.1 and Remark 4.1,
p. 25, monotonicity of the total externality and the minimal price; Section 1, p. 3, ETS-II). Let `τ`
be `μ`-strongly monotone on the feasible set, `g` constant emission factors, `B` a budget,
`xs t ∈ WE(τ + t g)` for `t ≥ 0`, and `m` the minimal price implementing `B`. For a corridor
`0 ≤ lo ≤ hi`, start at the floor `λ₀ = lo` and update
`λ_{k+1} = min(hi, max(lo, λ_k + α (G(x(λ_k)) − B)))` with `α > 0`, `α ‖g‖² ≤ μ`. Then the prices are
nondecreasing, stay in `[lo, min(hi, max(lo, m))]`, and converge to `min(hi, max(lo, m))`. -/
theorem section_7_price_corridor_trial_and_error_from_floor (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (lam : ℕ → ℝ) (h0 : lam 0 = lo)
    (hstep : ∀ k, lam (k + 1) = min hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))) :
    Monotone lam ∧ (∀ k, lo ≤ lam k ∧ lam k ≤ min hi (max lo m)) ∧
      Filter.Tendsto lam Filter.atTop (nhds (min hi (max lo m))) := by sorry

end CarbonPricingTraffic
