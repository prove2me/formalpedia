-- Prove2me | Theorems.hex_24.hex_ec.Thm_RoughSurfaceScattering_divergence_annulus
-- name    : RoughSurfaceScattering.divergence_annulus
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T15:04:09.950182+00:00
-- url     : https://prove2.me/theorems/24ec8c93-3f13-4372-af68-136c50d704e8
-- title:
--   Divergence theorem on an annulus
-- statement:
--   Let $0<a<b$ and let $(P,Q)$ be a $C^1$ (complex-valued) vector field on an open set $U\supseteq\{a\le|y-x|\le b\}$. Then
--   $$\int_0^{2\pi}(\cos\psi\,P+\sin\psi\,Q)(x+be_\psi)\,b\,d\psi-\int_0^{2\pi}(\cos\psi\,P+\sin\psi\,Q)(x+ae_\psi)\,a\,d\psi=\int_{\{a<|y-x|<b\}}(\partial_1P+\partial_2Q)\,dy,$$
--   where $e_\psi=(\cos\psi,\sin\psi)$.
--   *Proof idea.* In polar coordinates about $x$, $\rho\,\mathrm{div}F=\partial_\rho(\rho F_\rho)+\partial_\psi F_\psi$. Integrate over $[a,b]\times[0,2\pi]$: the $\partial_\psi$ term cancels by periodicity, the $\partial_\rho$ term gives the two circle fluxes, and the polar change of variables gives the area integral.
-- source:
--   The divergence (Gauss–Green) theorem in the plane for C^1 vector fields on a half-disc and on an annulus; used for Green's representation (Colton–Kress, Thm 2.1) in Lemma 2.4 of C. Wu and J. Yang, arXiv:2406.06129v2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- the divergence theorem on the annulus `{a < |y-x| < b}` -/
theorem divergence_annulus (x : R2) (a b : ℝ) (ha : 0 < a) (hab : a < b) (U : Set R2)
    (hU : IsOpen U) (hsub : {y : R2 | a ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • P (x + pt (b * Real.cos ψ) (b * Real.sin ψ)) +
          Real.sin ψ • Q (x + pt (b * Real.cos ψ) (b * Real.sin ψ))) * b) -
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • P (x + pt (a * Real.cos ψ) (a * Real.sin ψ)) +
          Real.sin ψ • Q (x + pt (a * Real.cos ψ) (a * Real.sin ψ))) * a) =
      ∫ y in {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b},
        (fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1)) := by sorry

end RoughSurfaceScattering
