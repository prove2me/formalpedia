-- Prove2me | Theorems.hex_3d.hex_2f.Thm_CarbonPricingTraffic_section_7_affine_generalized_cost_piecewise_linear
-- name    : CarbonPricingTraffic.section_7_affine_generalized_cost_piecewise_linear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:33:08.02185+00:00
-- url     : https://prove2.me/theorems/3d2f6e28-dfda-5a32-8bf8-791314e9607a
-- title:
--   Non-separable affine travel times: total generalized cost is continuous piecewise linear in the price with at most $2^{|P|}$ breakpoints
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the total generalized cost of the equilibrium, i.e. travel time plus carbon charges, is a continuous piecewise linear function of the carbon price. Neither of its two parts is piecewise linear on its own.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. Let $g$ be constant externality factors and let $x(\lambda)$ be the unique Wardrop equilibrium of the priced costs $c^\lambda_p(x)=\tau_p(x)+\lambda g_p$. Define the total generalized cost
--   $$C(\lambda)=\sum_{p\in P}\bigl(\tau_p(x(\lambda))+\lambda g_p\bigr)\,x_p(\lambda),$$
--   the total travel time plus the carbon revenue. Then $C$ is continuous on $[0,\infty)$, and there are breakpoints
--   $$0=t_0<t_1<\dots<t_n,\qquad n\le 2^{|P|},$$
--   such that $C$ is affine on each $[t_{k-1},t_k]$ and on $[t_n,\infty)$.
--
--   Total travel time is convex quadratic and carbon revenue concave quadratic on every piece of the equilibrium curve. Their curvatures cancel exactly, so only the slope of the generalized cost can change, and only at the at most $2^{|P|}$ points where the set of cheapest paths changes.
--
--   **Formalization Note.** The function $\lambda\mapsto C(\lambda)$ is recorded as a vector indexed by `Unit`, so that the platform predicate `IsContPiecewiseAffine` from `Def_CarbonPricingTraffic_PiecewiseAffine` applies to it.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: parametrized cost c^λ (p. 9); Section 6.2 (p. 36); Theorem 5.1 (p. 27); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the total generalized cost is a
continuous piecewise linear function of the price with at most `2^|P|` breakpoints** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: the
parametrized cost `c^λ_{i,p}(x) = τ_{i,p}(x) + λ g_{i,p}`, p. 9; Section 6.2, p. 36, total emission
and total travel time as functions of the price; Theorem 5.1, p. 27; Section 7, p. 40, extending
the algorithms beyond separable piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p`
with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be
symmetric) and constant externality factors `g`, and let `x(λ)` be the unique Wardrop equilibrium at
price `λ`. Then the total generalized cost `C(λ) = ∑_p (τ_p(x(λ)) + λ g_p) x_p(λ)` (total travel time
plus carbon charges) is continuous on `[0, ∞)` and affine between consecutive breakpoints
`0 = t_0 < … < t_n` and on `[t_n, ∞)`, with `n ≤ 2^|P|` (the curve `λ ↦ C(λ)` is recorded as a
`Unit`-indexed vector). -/
theorem section_7_affine_generalized_cost_piecewise_linear (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧
        IsContPiecewiseAffine (fun l (_ : Unit) => ∑ p, (τ (xf l) p + l * g0 p) * xf l p) n := by sorry

end CarbonPricingTraffic
