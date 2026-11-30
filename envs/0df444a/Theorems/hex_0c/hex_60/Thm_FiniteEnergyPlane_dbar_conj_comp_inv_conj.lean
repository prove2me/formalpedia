-- Prove2me | Theorems.hex_0c.hex_60.Thm_FiniteEnergyPlane_dbar_conj_comp_inv_conj
-- name    : FiniteEnergyPlane.dbar_conj_comp_inv_conj
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T17:06:07.317716+00:00
-- url     : https://prove2.me/theorems/0c60f664-348a-57f0-9b23-538806f1bfdb
-- title:
--   Cauchy-Riemann operator of the map conj(w(1/conj z))
-- statement:
--   Let $w:\mathbb{C}\to\mathbb{C}$, let $z\ne 0$, and suppose $w$ is real-differentiable at $1/\bar z$. Then $G(\zeta)=\overline{w(1/\bar\zeta)}$ is real-differentiable at $z$, and with $\bar\partial f=\partial_s f+i\,\partial_t f$ ($\zeta=s+it$):
--   $$\bar\partial G(z)=-\frac{1}{\bar z^{2}}\;\overline{\bar\partial w(1/\bar z)}.$$
--   In particular $|\bar\partial G(z)|=|\bar\partial w(1/\bar z)|/|z|^2$.
--
--   The map $\zeta\mapsto 1/\bar\zeta$ is the inversion in the unit circle. This identity is the pointwise relation between the Cauchy-Riemann operator of a map on the disk and of its transform on the exterior.
--
--   **Formalization Note** $\partial_s f=$ `fderiv ℝ f z 1` and $\partial_t f=$ `fderiv ℝ f z Complex.I`. The conjugation is `starRingEnd ℂ`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Complex

/-- Let `w : ℂ → ℂ` be real-differentiable at `(conj z)⁻¹`, `z ≠ 0`. Then
`G ζ = conj (w ((conj ζ)⁻¹))` is real-differentiable at `z` and
`∂ₛG(z) + i ∂ₜG(z) = -((conj z)⁻¹)² · conj ((∂ₛw + i ∂ₜw)((conj z)⁻¹))`. -/
theorem dbar_conj_comp_inv_conj (w : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hw : DifferentiableAt ℝ w (starRingEnd ℂ z)⁻¹) :
    DifferentiableAt ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z ∧
      fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z 1 +
          I * fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z I =
        -((starRingEnd ℂ z)⁻¹) ^ 2 *
          starRingEnd ℂ (fderiv ℝ w (starRingEnd ℂ z)⁻¹ 1 +
            I * fderiv ℝ w (starRingEnd ℂ z)⁻¹ I) := by
  sorry

end FiniteEnergyPlane
