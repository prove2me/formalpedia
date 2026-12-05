-- Prove2me | Theorems.hex_22.hex_27.Thm_FiniteEnergyPlane_exists_contDiff_det_fderiv_eq
-- name    : FiniteEnergyPlane.exists_contDiff_det_fderiv_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:27:43.444921+00:00
-- url     : https://prove2.me/theorems/22272d9f-ba9d-5819-a434-a33c9761ffe0
-- title:
--   Smooth maps of the plane with prescribed Jacobian
-- statement:
--   Let $f:\mathbb{C}\to\mathbb{R}$ be smooth and $z_0\in\mathbb{C}$. Then there is a smooth map $\psi:\mathbb{C}\to\mathbb{C}$ with $\psi(z_0)=0$ and
--   $$\det D\psi(z)=f(z)\qquad\text{for every } z\in\mathbb{C}.$$
--
--   Every smooth function on the plane is the Jacobian determinant of a smooth map defined on the whole plane. Where $f>0$ such a map is an orientation-preserving local diffeomorphism that carries $f\,ds\wedge dt$ to the standard area form, i.e. an area-normalizing chart.
--
--   **Formalization Note** The plane is `ℂ` as a real vector space; the Jacobian determinant is `LinearMap.det` of `fderiv ℝ ψ z`, and smoothness is `ContDiff ℝ ∞`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Every smooth function on the plane is the Jacobian determinant of a smooth map. For a smooth
`f : ℂ → ℝ` and a point `z₀` there is a smooth `ψ : ℂ → ℂ` with `ψ z₀ = 0` whose Jacobian
determinant equals `f` at every point. -/
theorem exists_contDiff_det_fderiv_eq (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z₀ : ℂ) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ ψ z₀ = 0 ∧
      ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) = f z := by
  sorry

end FiniteEnergyPlane
