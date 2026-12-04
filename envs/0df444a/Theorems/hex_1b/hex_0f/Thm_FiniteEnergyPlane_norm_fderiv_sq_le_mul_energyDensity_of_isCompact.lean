-- Prove2me | Theorems.hex_1b.hex_0f.Thm_FiniteEnergyPlane_norm_fderiv_sq_le_mul_energyDensity_of_isCompact
-- name    : FiniteEnergyPlane.norm_fderiv_sq_le_mul_energyDensity_of_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T23:35:29.679307+00:00
-- url     : https://prove2.me/theorems/1b0ffb6d-95a3-5b7b-8b03-1e3eeb664972
-- title:
--   Hofer's energy density dominates the Dirichlet density over a compact part of the symplectization
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^{2n+2}\setminus\{0\}=\mathbb{R}\times S$, with symplectization coordinate $a$.
--
--   Let $K\subset\mathbb{R}^{2n+2}$ be compact with $0\notin K$, and let $c_0>0$. Then there is a constant $C\ge 0$ with the following property. Let $u:\mathbb{C}\to\mathbb{R}^{2n+2}$ be differentiable at $z$ with $\bar\partial_{\tilde J}u(z)=0$ and $u(z)\in K$, and let $\varphi:\mathbb{R}\to\mathbb{R}$ satisfy $\varphi'(a(u(z)))\ge c_0$ and $\varphi(a(u(z)))\ge c_0$. Then
--   $$|Du(z)|^2\le C\,\big(u^*d(\varphi(a)\lambda)\big)(z),$$
--   where the right side is the integrand of Hofer's energy with respect to $ds\wedge dt$.
--
--   Role: a pointwise comparison, uniform over maps and weights, that turns bounds on Hofer's energy into bounds on the Euclidean Dirichlet energy of a pseudoholomorphic curve whose image stays in a compact part of the symplectization.
--
--   **Formalization Note** $|Du(z)|$ is the operator norm of `fderiv ℝ u z`; the energy integrand is `energyDensity H φ u z`, and $a$ is `aCoord H`. No regularity of $\varphi$ is assumed beyond the two pointwise inequalities (`deriv φ` is the derivative, zero where $\varphi$ is not differentiable).
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Over a compact part of the symplectization, Hofer's energy integrand dominates the Euclidean
Dirichlet integrand of a `J̃`-holomorphic map. Let `K ⊆ ℝ^{2n+2}` be compact with `0 ∉ K` and
`c₀ > 0`. There is `C ≥ 0` such that for every map `u : ℂ → ℝ^{2n+2}` that is differentiable at
`z`, satisfies `∂̄_{J̃} u(z) = 0` and `u(z) ∈ K`, and every `φ : ℝ → ℝ` with `φ'(a(u(z))) ≥ c₀`
and `φ(a(u(z))) ≥ c₀`, one has `‖Du(z)‖² ≤ C · energyDensity H φ u z`. -/
theorem norm_fderiv_sq_le_mul_energyDensity_of_isCompact {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (K : Set (V n)) (hK : IsCompact K) (hK0 : (0 : V n) ∉ K)
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℂ → V n) (z : ℂ) (φ : ℝ → ℝ), DifferentiableAt ℝ u z →
      JHolomorphic.dbarJ (Jtilde H J) u z = 0 → u z ∈ K →
      c₀ ≤ deriv φ (aCoord H (u z)) → c₀ ≤ φ (aCoord H (u z)) →
      ‖fderiv ℝ u z‖ ^ 2 ≤ C * energyDensity H φ u z := by
  sorry

end FiniteEnergyPlane
