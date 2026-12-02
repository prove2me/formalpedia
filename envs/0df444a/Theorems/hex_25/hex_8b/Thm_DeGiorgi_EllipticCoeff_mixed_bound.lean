-- Prove2me | Theorems.hex_25.hex_8b.Thm_DeGiorgi_EllipticCoeff_mixed_bound
-- name    : DeGiorgi.EllipticCoeff.mixed_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:37:37.155568+00:00
-- url     : https://prove2.me/theorems/258b8d71-f0ec-57c6-aeda-7582893f6ce3
-- title:
--   Elliptic Coeff: mixed bound
-- statement:
--   Mixed bilinear bound needed by the variational branch.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L218-L246
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L218-L246

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)

theorem DeGiorgi.EllipticCoeff.mixed_bound :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ ζ : AmbientSpace d,
      |⟪ζ, matMulE (A.a x) ξ⟫_ℝ| ≤ A.Λ * ‖ζ‖ * ‖ξ‖ := by sorry
