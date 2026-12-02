-- Prove2me | Theorems.hex_47.hex_1d.Thm_DeGiorgi_EllipticCoeff_mulVec_sq_le
-- name    : DeGiorgi.EllipticCoeff.mulVec_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:36:48.564677+00:00
-- url     : https://prove2.me/theorems/471d6872-74e7-5f9a-8ff6-b0d8fe72f224
-- title:
--   Elliptic Coeff: mul Vec sq le
-- statement:
--   Mixed quadratic bound derived from inverse coercivity.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L166-L186
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L166-L186

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)

theorem DeGiorgi.EllipticCoeff.mulVec_sq_le :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ : AmbientSpace d,
      ‖matMulE (A.a x) ξ‖ ^ 2 ≤ A.Λ * ⟪ξ, matMulE (A.a x) ξ⟫_ℝ := by sorry
