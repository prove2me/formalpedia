-- Prove2me | Theorems.hex_3d.hex_3d.Thm_DeGiorgi_weakProblemRHSOfFieldAndDatum_eq_of_memH01
-- name    : DeGiorgi.weakProblemRHSOfFieldAndDatum_eq_of_memH01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:45.212148+00:00
-- url     : https://prove2.me/theorems/3d3de8a9-35bf-5949-8899-4b058cf82962
-- title:
--   De Giorgi: weak Problem RHSOf Field And Datum eq of mem H01
-- statement:
--   On `H₀¹(Ω)`, the shifted raw RHS agrees with the natural lifted
--   functional.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L559-L581
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L559-L581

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

theorem DeGiorgi.weakProblemRHSOfFieldAndDatum_eq_of_memH01
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {F : E → E} {u₀ : E → ℝ} (hu₀ : MemW1pWitness 2 u₀ Ω)
    {v : E → ℝ} (hv0 : MemH01 v Ω) (hv : MemW1pWitness 2 v Ω) :
    weakProblemRHSOfFieldAndDatum (A := A) (Ω := Ω) F hu₀ v =
      divergenceRHSOfField F hv - bilinFormOfCoeff A hu₀ hv := by sorry
