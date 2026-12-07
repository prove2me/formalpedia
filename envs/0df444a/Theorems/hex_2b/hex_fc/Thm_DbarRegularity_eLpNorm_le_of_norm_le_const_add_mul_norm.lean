-- Prove2me | Theorems.hex_2b.hex_fc.Thm_DbarRegularity_eLpNorm_le_of_norm_le_const_add_mul_norm
-- name    : DbarRegularity.eLpNorm_le_of_norm_le_const_add_mul_norm
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T10:43:59.221004+00:00
-- url     : https://prove2.me/theorems/2bfc2990-3ff3-53f8-a9b8-4c65344c00e8
-- title:
--   L^p bound from a pointwise affine bound in the norms of two functions
-- statement:
--   Let $(\alpha,\mu)$ be a measure space, $E,F,G$ normed groups, $1\le p<\infty$, $u:\alpha\to F$ and $w:\alpha\to G$ a.e. strongly measurable, and $c_0,c_1,c_2\ge0$. If $g:\alpha\to E$ satisfies $\|g(x)\|\le c_0+c_1\|u(x)\|+c_2\|w(x)\|$ for $\mu$-a.e. $x$, then
--   $$\|g\|_{L^p(\mu)}\le c_0\,\mu(\alpha)^{1/p}+c_1\|u\|_{L^p(\mu)}+c_2\|w\|_{L^p(\mu)}.$$
--
--   Role: one of the inputs of `DbarRegularity.sobolevNorm_one_superposition_remainder_le` (the $W^{1,p}$ bound for the second-order remainder of a superposition operator on the unit disk); it converts pointwise bounds into $L^p$ bounds.
--
--   **Formalization Note**: the $L^p$ norms are `eLpNorm · p μ` in `ℝ≥0∞`, $\mu(\alpha)^{1/p}$ is `μ Set.univ ^ (1 / p.toReal)`, the constants enter as `ENNReal.ofReal cᵢ`, and $p\in$ `ℝ≥0∞` with `1 ≤ p`, `p ≠ ⊤`.
-- source:
--   Standard

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- `L^p` bound from a pointwise bound: if `1 ≤ p < ∞` and `‖g x‖ ≤ c₀ + c₁ ‖u x‖ + c₂ ‖w x‖` for
`μ`-a.e. `x`, with `c₀, c₁, c₂ ≥ 0` and `u, w` a.e. strongly measurable, then
`‖g‖_p ≤ c₀ μ(univ)^{1/p} + c₁ ‖u‖_p + c₂ ‖w‖_p`. -/
theorem eLpNorm_le_of_norm_le_const_add_mul_norm {α E F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (g : α → E) (u : α → F) (w : α → G)
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ) (c₀ c₁ c₂ : ℝ)
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ c₀ + c₁ * ‖u x‖ + c₂ * ‖w x‖) :
    eLpNorm g p μ ≤ ENNReal.ofReal c₀ * μ Set.univ ^ (1 / p.toReal) +
      ENNReal.ofReal c₁ * eLpNorm u p μ + ENNReal.ofReal c₂ * eLpNorm w p μ := by
  sorry

end DbarRegularity
