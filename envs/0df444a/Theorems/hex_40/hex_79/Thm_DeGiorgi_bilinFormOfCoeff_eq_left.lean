-- Prove2me | Theorems.hex_40.hex_79.Thm_DeGiorgi_bilinFormOfCoeff_eq_left
-- name    : DeGiorgi.bilinFormOfCoeff_eq_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:58.887986+00:00
-- url     : https://prove2.me/theorems/40798728-f005-59cd-a0d7-dbf3d7bb14da
-- title:
--   De Giorgi: bilin Form Of Coeff eq left
-- statement:
--   The bilinear form does not depend on the chosen `W^{1,2}` witness in the
--   left slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L195-L207
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L195-L207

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

theorem DeGiorgi.bilinFormOfCoeff_eq_left
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {u v : E → ℝ}
    (hu₁ hu₂ : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormOfCoeff A hu₁ hv = bilinFormOfCoeff A hu₂ hv := by sorry
