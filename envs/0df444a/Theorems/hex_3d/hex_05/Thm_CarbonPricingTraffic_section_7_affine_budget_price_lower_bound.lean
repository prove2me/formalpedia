-- Prove2me | Theorems.hex_3d.hex_05.Thm_CarbonPricingTraffic_section_7_affine_budget_price_lower_bound
-- name    : CarbonPricingTraffic.section_7_affine_budget_price_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:15:04.000493+00:00
-- url     : https://prove2.me/theorems/3d0507a8-d01f-584a-a7c6-17422774210d
-- title:
--   Strictly monotone affine travel times: any budget-implementing price is proportional to the required abatement
-- statement:
--   Section 5.2 of the source (p. 32) computes the *minimal* carbon price $\lambda \ge 0$ whose equilibrium meets an emission budget $B$, i.e. $G(x(\lambda)) \le B$. For strictly monotone affine travel times, this result gives an explicit lower bound on every such price, as part of the extension beyond separable piecewise-affine travel times that Section 7 calls for.
--
--   **Setting.** The travel times are
--
--   $$
--   \tau_p(x) = \sum_q A_{p,q}\, x_q + b_p ,
--   $$
--
--   where $A$ is strictly monotone, $\langle z, Az\rangle > 0$ for all $z \ne 0$. There is one pollutant with constant factors $g_p$, and the total emission of a flow $x$ is $G(x) = \sum_p g_p x_p$.
--
--   **Claim.** There is a constant $m > 0$ with the following property. Let $B$ be any budget, let $x^0$ be an equilibrium without pricing, and let $x$ be an equilibrium at a price $\lambda \ge 0$ that meets the budget, $G(x) \le B$. Then
--
--   $$
--   \lambda\, \|g\|_2^2 \;\ge\; m\,\bigl(G(x^0) - B\bigr).
--   $$
--
--   So whenever $g \neq 0$, every price that implements the budget, in particular the minimal one, is at least
--
--   $$
--   \frac{m\,\bigl(G(x^0) - B\bigr)}{\|g\|_2^2},
--   $$
--
--   which is proportional to the required abatement $G(x^0) - B$. The constant $m$ is the strong-monotonicity modulus of $A$. Such a bound can be used to initialise the lower end of the binary search of Section 5.2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.2 (p. 32, minimal price with G(x(lambda)) <= B); Lemma 4.1 (p. 25); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine travel times: a lower bound on any price that implements an
emission budget** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 5.2, p. 32: the minimal price `λ ≥ 0` with `G(x(λ)) ≤ B`; Lemma 4.1,
p. 25; Section 7, p. 40, extending the algorithms beyond separable piecewise-affine travel times).
Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every
nonzero `z`) and constant externality factors `g`, and write `G(x) = ∑_p g_p x_p`. Then there is a
constant `m > 0` such that, for every budget `B`, every price `λ ≥ 0` whose equilibrium meets the
budget satisfies
`λ ‖g‖₂² ≥ m (G(x⁰) − B)`,
where `x⁰` is the equilibrium without pricing. In particular every implementing price, and hence
the minimal one, is at least `m (G(x⁰) − B) / ‖g‖₂²` when `g ≠ 0`. -/
theorem section_7_affine_budget_price_lower_bound (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧ ∀ (B l : ℝ), 0 ≤ l → ∀ x₀ ∈ N.WE1 τ g0 0, ∀ x ∈ N.WE1 τ g0 l,
      N.G1 g0 x ≤ B → m * (N.G1 g0 x₀ - B) ≤ l * ∑ ip, g0 ip ^ 2 := by sorry

end CarbonPricingTraffic
