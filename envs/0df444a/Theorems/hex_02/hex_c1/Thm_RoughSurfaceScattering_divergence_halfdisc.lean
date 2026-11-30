-- Prove2me | Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
-- name    : RoughSurfaceScattering.divergence_halfdisc
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T15:04:10.138013+00:00
-- url     : https://prove2.me/theorems/02c1cafd-e7de-4687-9d4c-d7b2f24fa75c
-- title:
--   Divergence theorem on the lower half-disc
-- statement:
--   Let $(P,Q)$ be a $C^1$ (complex-valued) vector field on an open set $U$ containing the closed lower half-disc $\{|y-(0,h)|\le R,\ y_2\le h\}$, with $R>0$. Then
--   $$\int_{-R}^RQ(t,h)\,dt+\int_{-\pi}^0\big(\cos\varphi\,P+\sin\varphi\,Q\big)\big(R\cos\varphi,h+R\sin\varphi\big)R\,d\varphi=\int_{\{|y-(0,h)|<R,\ y_2<h\}}(\partial_1P+\partial_2Q)\,dy .$$
--   The boundary consists of the segment of $\{y_2=h\}$, with outward normal $e_2$, and the lower semicircle, with outward normal radial.
--   *Proof idea.* Use polar coordinates about $(0,h)$: the half-disc is the polar rectangle $[0,R]\times[-\pi,0]$, and $\rho\,\mathrm{div}F=\partial_\rho(\rho F_\rho)+\partial_\theta F_\theta$. The rectangle Gauss–Green theorem then applies, and the two rays $\theta=0,-\pi$ give the segment integral.
-- source:
--   The divergence (Gauss–Green) theorem in the plane for C^1 vector fields on a half-disc and on an annulus; used for Green's representation (Colton–Kress, Thm 2.1) in Lemma 2.4 of C. Wu and J. Yang, arXiv:2406.06129v2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- the divergence theorem on the lower half-disc `{|y-(0,h)| < R, y₂ < h}` -/
theorem divergence_halfdisc (h R : ℝ) (hR : 0 < R) (U : Set R2) (hU : IsOpen U)
    (hsub : {y : R2 | ‖y - pt 0 h‖ ≤ R ∧ y 1 ≤ h} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∫ t in (-R)..R, Q (pt t h)) +
      (∫ φ in (-Real.pi)..0,
        (Real.cos φ • P (pt (R * Real.cos φ) (h + R * Real.sin φ)) +
          Real.sin φ • Q (pt (R * Real.cos φ) (h + R * Real.sin φ))) * R) =
      ∫ y in {y : R2 | ‖y - pt 0 h‖ < R ∧ y 1 < h},
        (fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1)) := by sorry

end RoughSurfaceScattering
