-- Prove2me | Theorems.hex_36.hex_9c.Thm_FiniteEnergyPlane_exists_bilin_tame_isotropic_of_isCompl_map
-- name    : FiniteEnergyPlane.exists_bilin_tame_isotropic_of_isCompl_map
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T11:52:59.447398+00:00
-- url     : https://prove2.me/theorems/369cd8dd-6471-5128-9747-68110908758a
-- title:
--   A taming 2-form for a linear complex structure for which a totally real subspace is isotropic
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $J_0:E\to E$ a linear map with $J_0^2=-\mathrm{id}$, and $L\subset E$ a linear subspace with
--   $$E=L\oplus J_0L .$$
--   Then there is an antisymmetric continuous bilinear form $\sigma$ on $E$ such that
--   $$\sigma(\xi,\eta)=0\quad(\xi,\eta\in L),\qquad \|\xi\|^2\le c\,\sigma(\xi,J_0\xi)\quad(\xi\in E)$$
--   for some constant $c>0$. That is, $\sigma$ tames $J_0$ uniformly and $L$ is isotropic for $\sigma$.
--
--   Role: a constant 2-form adapted at once to an almost complex structure at a point and to a totally real boundary condition, for estimates of pseudoholomorphic maps with that boundary condition.
--
--   **Formalization Note** $J_0$ is a continuous linear map with `J₀.comp J₀ = -ContinuousLinearMap.id ℝ E`; the splitting is `IsCompl L (L.map J₀)`. $\sigma$ is `E →L[ℝ] E →L[ℝ] ℝ` with `σ ξ η = -σ η ξ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32 (auxiliary statement)

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Projection

namespace FiniteEnergyPlane

/-- A taming 2-form for a linear complex structure with a totally real subspace isotropic. Let `E`
be a finite-dimensional real normed space, `J₀` a linear map with `J₀ ∘ J₀ = -id`, and `L` a
subspace with `E = L ⊕ J₀ L`. Then there is an antisymmetric continuous bilinear form `σ` on `E`
that vanishes on `L × L` and tames `J₀` uniformly: `‖ξ‖² ≤ c σ(ξ, J₀ ξ)` for some `c > 0`. -/
theorem exists_bilin_tame_isotropic_of_isCompl_map {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J₀ : E →L[ℝ] E)
    (hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (L : Submodule ℝ E)
    (hL : IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ σ : E →L[ℝ] E →L[ℝ] ℝ, (∀ ξ η, σ ξ η = -σ η ξ) ∧ (∀ ξ ∈ L, ∀ η ∈ L, σ ξ η = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ξ, ‖ξ‖ ^ 2 ≤ c * σ ξ (J₀ ξ) := by
  sorry

end FiniteEnergyPlane
