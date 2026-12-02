-- Prove2me | Theorems.hex_0c.hex_f4.Thm_DeGiorgi_bilinFormOfCoeff_add_left
-- name    : DeGiorgi.bilinFormOfCoeff_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:50:01.629345+00:00
-- url     : https://prove2.me/theorems/0cf452f0-92b1-5c3c-87c7-3c09c145c1e3
-- title:
--   De Giorgi: bilin Form Of Coeff add left
-- statement:
--   The bilinear form is additive in the left slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L243-L256
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L243-L256

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.bilinFormOfCoeff_add_left
    {Ω : Set E} {u₁ u₂ v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu₁ : MemW1pWitness 2 u₁ Ω)
    (hu₂ : MemW1pWitness 2 u₂ Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormOfCoeff A (hu₁.add hu₂) hv =
      bilinFormOfCoeff A hu₁ hv + bilinFormOfCoeff A hu₂ hv := by sorry
