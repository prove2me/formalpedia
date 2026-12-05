-- Prove2me | Theorems.hex_1e.hex_8d.Thm_FiniteEnergyPlane_exists_pos_bilin_apply_of_coercive_fderiv
-- name    : FiniteEnergyPlane.exists_pos_bilin_apply_of_coercive_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:23.273356+00:00
-- url     : https://prove2.me/theorems/1e8d147d-8205-5090-baa1-993529736010
-- title:
--   Positivity of a bilinear pairing near a zero of a vector field
-- statement:
--   Let $E$ be a real normed space, $V:E\to E$ differentiable at $x_0$ with $V(x_0)=0$, and $\beta$ a continuous bilinear form on $E$. Suppose there is $\kappa>0$ with
--   $$\kappa\,\|w\|^2\le\beta\big(w,\,DV(x_0)w\big)\qquad\text{for all } w\in E .$$
--   Then there is $\delta>0$ such that
--   $$\beta\big(x-x_0,\,V(x)\big)>0\qquad\text{whenever } 0<\|x-x_0\|<\delta .$$
--
--   With $\beta$ the polarization of a quadratic form $Q$ centred at $x_0$, this says that $Q$ is strictly increasing along $V$ on a punctured neighbourhood of a zero of $V$ as soon as it is so, uniformly, for the linearization: a local Lyapunov criterion.
--
--   **Formalization Note** `β : E →L[ℝ] E →L[ℝ] ℝ`; the conclusion is stated for `β (x - x₀) (V x)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Mathlib

namespace FiniteEnergyPlane

/-- Positivity of a bilinear pairing near a zero. Let `V : E → E` be differentiable at `x₀` with
`V x₀ = 0`, and let `β` be a continuous bilinear form with `κ ‖w‖² ≤ β w (DV(x₀) w)` for all `w`,
where `κ > 0`. Then there is `δ > 0` such that `β (x - x₀) (V x) > 0` whenever
`0 < ‖x - x₀‖ < δ`. -/
theorem exists_pos_bilin_apply_of_coercive_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E → E) (x₀ : E) (hV : DifferentiableAt ℝ V x₀) (hV0 : V x₀ = 0)
    (β : E →L[ℝ] E →L[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hβ : ∀ w, κ * ‖w‖ ^ 2 ≤ β w (fderiv ℝ V x₀ w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < ‖x - x₀‖ → ‖x - x₀‖ < δ → 0 < β (x - x₀) (V x) := by
  sorry

end FiniteEnergyPlane
