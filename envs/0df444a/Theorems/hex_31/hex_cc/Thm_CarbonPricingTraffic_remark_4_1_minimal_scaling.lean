-- Prove2me | Theorems.hex_31.hex_cc.Thm_CarbonPricingTraffic_remark_4_1_minimal_scaling
-- name    : CarbonPricingTraffic.remark_4_1_minimal_scaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:43:05.000488+00:00
-- url     : https://prove2.me/theorems/31ccc71f-dab9-5806-8d25-5df746d96165
-- title:
--   Pricing along a fixed direction: a minimal scaling factor for a weighted budget exists
-- statement:
--   A regulator who prices several pollutants in fixed proportions $w$ (for example, by their damage per unit) and scales the whole price vector by one factor $t$ faces a single-parameter problem. This theorem shows that the smallest scaling factor achieving a budget on the weighted emissions exists, for arbitrary continuous travel times.
--
--   Let $F$ be the set of feasible flows and let the travel times $\tau$ be continuous on $F$. Let $J$ be a finite set of pollutants with constant emission rates $g_{j,p}$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p = \tau_p + \sum_j \lambda_j g_{j,p}$. Fix a direction $w \in \mathbb{R}^J$ and a bound $b \in \mathbb{R}$, and suppose that for some $t \ge 0$ there is $x \in \mathrm{WE}(t\,w)$ with
--   $$
--   \sum_{j \in J} w_j\, G_j(x) \le b .
--   $$
--   Then the set of such scaling factors has a least element: there is $t_0 \ge 0$ such that
--
--   1. some $x \in \mathrm{WE}(t_0 w)$ satisfies $\sum_j w_j G_j(x) \le b$, and
--   2. every $t \ge 0$ with an equilibrium $x \in \mathrm{WE}(t w)$ satisfying $\sum_j w_j G_j(x) \le b$ has $t_0 \le t$.
--
--   Remark 4.1 of the source applies the single-pollutant theory to the weighted externality along price vectors $\alpha w$, and mentions a binary search for the minimal price. Lemma 5.6 uses the minimal implementing price for one pollutant. This theorem shows that the minimum along a price direction is attained without any potential or monotonicity assumption: continuity of $\tau$ suffices.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Remark 4.1 (p. 25, price vectors α·w and binary search for the minimal price); Lemma 5.6 and Claim 5.1 (p. 34).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pricing along a fixed direction: a minimal scaling factor implementing a weighted budget
exists** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: Remark 4.1, p. 25, prices `α w` along a weight vector `w` and the binary search
for the minimal price; Lemma 5.6 and Claim 5.1, p. 34, the minimal price for one pollutant). Let `τ`
be continuous on `F`, let the externalities be constant, `g_{j,p}`, fix `w ∈ ℝ^J` and `b ∈ ℝ`, and
suppose some scaling `t ≥ 0` admits an equilibrium `x ∈ WE(t w)` with `∑_j w_j G_j(x) ≤ b`. Then
there is a least such scaling `t₀ ≥ 0`. -/
theorem remark_4_1_minimal_scaling (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (w : J → ℝ) (b : ℝ)
    (hb : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) (t • w),
      ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) :
    ∃ t₀ : ℝ, (0 ≤ t₀ ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) (t₀ • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) ∧
      ∀ t : ℝ, 0 ≤ t → (∃ x ∈ N.WE τ (Inst.constExt g0) (t • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) → t₀ ≤ t := by sorry

end CarbonPricingTraffic
