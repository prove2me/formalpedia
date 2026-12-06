-- Prove2me | Theorems.hex_29.hex_75.Thm_FiniteEnergyPlane_exists_hasLoopWind_re_mul_add_im_mul_of_det_pos
-- name    : FiniteEnergyPlane.exists_hasLoopWind_re_mul_add_im_mul_of_det_pos
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:00:42.254044+00:00
-- url     : https://prove2.me/theorems/29751fcd-cba2-58b1-b9cd-747a755bdc52
-- title:
--   Winding number one of a real-linear twist of a field with a positive nondegenerate zero
-- statement:
--   Let $V:\mathbb{C}\to\mathbb{C}$ be $C^1$ (as a map of $\mathbb{R}^2$) with $V(z_0)=0$ and $\det DV(z_0)>0$, and let $p,q:\mathbb{C}\to\mathbb{C}$ be continuous on a ball $B(z_0,R)$, $R>0$, with $\operatorname{Im}\big(\overline{p(z_0)}\,q(z_0)\big)>0$. Then there is $r>0$ such that for every $\rho\in(0,r)$ the loop
--   $$t\mapsto \operatorname{Re}V(z)\,p(z)+\operatorname{Im}V(z)\,q(z),\qquad z=z_0+\rho e^{2\pi i t},$$
--   is a loop in $\mathbb{C}\setminus\{0\}$ with winding number $1$.
--
--   Role: computes the local index at a positive nondegenerate zero of a planar vector field after it is pushed into another oriented plane bundle by a continuously varying orientation-preserving frame $(p,q)$; used for the winding of tangent line fields of surfaces in contact planes near elliptic points.
--
--   **Formalization Note** $\det DV(z_0)$ is `LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ)`; the circle is `z₀ + ccwLoop ρ t`; winding numbers are `FiniteEnergyPlane.HasLoopWind`.
-- source:
--   Standard local degree of a nondegenerate zero; cf. J. Milnor, Topology from the Differentiable Viewpoint, University Press of Virginia 1965, Section 6

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Let `V : ℂ → ℂ` be `C¹` with `V z₀ = 0` and `det DV(z₀) > 0`, and let `p, q : ℂ → ℂ` be continuous
on a ball about `z₀` with `Im(conj (p z₀) · q z₀) > 0`. Then for every small radius `ρ > 0` the loop
`t ↦ Re V(z) · p z + Im V(z) · q z`, `z = z₀ + ρ e^{2πit}`, has winding number `1`. -/
theorem exists_hasLoopWind_re_mul_add_im_mul_of_det_pos (V p q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ)
    (hR : 0 < R) (hV : ContDiff ℝ 1 V) (hV0 : V z₀ = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ))
    (hp : ContinuousOn p (ball z₀ R)) (hq : ContinuousOn q (ball z₀ R))
    (hpq : 0 < (starRingEnd ℂ (p z₀) * q z₀).im) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t =>
      ((V (z₀ + ccwLoop ρ t)).re : ℂ) * p (z₀ + ccwLoop ρ t) +
        ((V (z₀ + ccwLoop ρ t)).im : ℂ) * q (z₀ + ccwLoop ρ t)) 1 := by
  sorry

end FiniteEnergyPlane
