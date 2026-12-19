-- Prove2me | Theorems.hex_32.hex_e4.Thm_CarbonPricingTraffic_section_7_affine_curve_breakpoint_bound
-- name    : CarbonPricingTraffic.section_7_affine_curve_breakpoint_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:22:35.609773+00:00
-- url     : https://prove2.me/theorems/32e467b1-8635-5124-8d8c-f505eac6c34c
-- title:
--   Non-separable affine travel times: the equilibrium curve is continuous piecewise affine with at most $2^{|P|}$ breakpoints
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the equilibrium flow is a continuous, piecewise affine function of the carbon price. The number of breakpoints is at most the number of subsets of paths.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z\in\mathbb R^P$. It need not be symmetric. Let $g$ be constant externality factors of a single externality class. Then:
--
--   1. for every price $\lambda$ there is exactly one Wardrop equilibrium $x(\lambda)$ of the priced costs $\tau_p(x)+\lambda g_p$;
--   2. the map $\lambda\mapsto x(\lambda)$ is continuous on $[0,\infty)$, and there are breakpoints
--   $$0=t_0<t_1<\dots<t_n,\qquad n\le 2^{|P|},$$
--   such that $x$ is affine on each interval $[t_{k-1},t_k]$, $k=1,\dots,n$, and on the half-line $[t_n,\infty)$.
--
--   This sharpens the bound $n\le 2\cdot2^{|P|}$ of the companion result `section_7_affine_curve_piecewise_affine`. The improvement comes from the fact that each support class contributes at most one breakpoint, namely its right end.
--
--   **Formalization Note.** The curve is expressed with the platform predicate `IsContPiecewiseAffine` from the definition file `Def_CarbonPricingTraffic_PiecewiseAffine`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Theorem 5.1 (p. 27); Section 7 (p. 40), extending the algorithms beyond separable piecewise-affine travel times.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the equilibrium curve is continuous
piecewise affine with at most `2^|P|` breakpoints after `0`** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27: "a continuous,
piecewise affine function `λ ↦ x(λ)`" with `O(2^{|I||E|}(K+1)^{|E|})` breakpoints, there for
separable piecewise-affine travel times; Section 7, p. 40, extending the algorithms beyond separable
piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix
`A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric) and constant externality
factors `g`. Then the map `λ ↦ x(λ)` sending each price to its unique Wardrop equilibrium is
continuous on `[0, ∞)` and piecewise affine with breakpoints `0 = t_0 < t_1 < … < t_n`,
`n ≤ 2^|P|`: `x` is affine on each `[t_{k-1}, t_k]` and on `[t_n, ∞)`. -/
theorem section_7_affine_curve_breakpoint_bound (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ IsContPiecewiseAffine xf n := by sorry

end CarbonPricingTraffic
