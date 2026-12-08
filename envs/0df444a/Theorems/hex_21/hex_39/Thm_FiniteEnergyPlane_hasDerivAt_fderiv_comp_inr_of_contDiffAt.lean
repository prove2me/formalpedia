-- Prove2me | Theorems.hex_21.hex_39.Thm_FiniteEnergyPlane_hasDerivAt_fderiv_comp_inr_of_contDiffAt
-- name    : FiniteEnergyPlane.hasDerivAt_fderiv_comp_inr_of_contDiffAt
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T18:09:24.514494+00:00
-- url     : https://prove2.me/theorems/2139c116-a473-559c-a458-866bf48c1c20
-- title:
--   Mixed partial derivatives commute for a C^2 map on R x E
-- statement:
--   Let $E$, $G$ be real normed spaces and $A:\mathbb{R}\times E\to G$ be $C^2$ at $(0,z)$. Then $\tau\mapsto D_zA(\tau,z)$ (the partial derivative in the second variable, a continuous linear map $E\to G$) is differentiable at $\tau=0$, with derivative equal to the derivative at $z$ of $z'\mapsto\partial_\tau A(0,z')$.
--
--   Role: interchanging a parameter derivative with a spatial derivative, e.g. to compute the linearization of a nonlinear differential operator along a one-parameter family.
--
--   **Formalization Note** $D_zA(\tau,z)$ is `(fderiv ℝ A (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)` and $\partial_\tau A(0,z')$ is `fderiv ℝ A (0, z') (1, 0)`; $C^2$ is `ContDiffAt ℝ 2 A (0, z)`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace FiniteEnergyPlane

open Filter Topology

/-- Mixed partial derivatives of a `C²` map `A : ℝ × E → G` commute: the `τ`-derivative at `0` of
the partial derivative `D_z A(τ, z)` is the derivative in `z` of `z' ↦ ∂_τ A(0, z')`. -/
theorem hasDerivAt_fderiv_comp_inr_of_contDiffAt {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (A : ℝ × E → G) (z : E)
    (hA : ContDiffAt ℝ 2 A (0, z)) :
    HasDerivAt (fun τ : ℝ => (fderiv ℝ A (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (fderiv ℝ (fun z' => fderiv ℝ A (0, z') (1, 0)) z) 0 := by
  sorry

end FiniteEnergyPlane
