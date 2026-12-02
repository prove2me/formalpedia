-- Prove2me | solution 1 for DeGiorgi.bilinFormOfCoeff_add_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:52:30.739557+00:00
-- url     : https://prove2.me/submissions/cd8d348c-0b40-4b4e-ad1c-bdb58cad57e9

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
import Theorems.hex_ce.hex_17.Thm_DeGiorgi_bilinFormIntegrandOfCoeff_add_right
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u v₁ v₂ : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hv₁ : MemW1pWitness 2 v₁ Ω)
    (hv₂ : MemW1pWitness 2 v₂ Ω) :
    bilinFormOfCoeff A hu (hv₁.add hv₂) =
      bilinFormOfCoeff A hu hv₁ + bilinFormOfCoeff A hu hv₂ := by
  rw [bilinFormOfCoeff, bilinFormOfCoeff, bilinFormOfCoeff,
    bilinFormIntegrandOfCoeff_add_right]
  exact
    integral_add
      (integrable_bilinFormIntegrandOfCoeff A hu hv₁)
      (integrable_bilinFormIntegrandOfCoeff A hu hv₂)
end DeGiorgi
