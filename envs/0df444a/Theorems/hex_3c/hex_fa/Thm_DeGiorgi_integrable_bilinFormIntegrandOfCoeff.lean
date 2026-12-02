-- Prove2me | Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
-- name    : DeGiorgi.integrable_bilinFormIntegrandOfCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:26.449034+00:00
-- url     : https://prove2.me/theorems/3cfaa3b6-150d-5fd8-b584-8fd20e9f40f4
-- title:
--   De Giorgi: integrable bilin Form Integrand Of Coeff
-- statement:
--   The bilinear-form integrand is integrable on `Ω`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L80-L101
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L80-L101

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.integrable_bilinFormIntegrandOfCoeff
    {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    Integrable (bilinFormIntegrandOfCoeff A hu hv) (volume.restrict Ω) := by sorry
