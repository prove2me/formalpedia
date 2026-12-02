-- Prove2me | Theorems.hex_3a.hex_ae.Thm_DeGiorgi_bilinFormIntegrandOfCoeff_smul_right
-- name    : DeGiorgi.bilinFormIntegrandOfCoeff_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:37.542158+00:00
-- url     : https://prove2.me/theorems/3aae0517-9bb4-56ea-9e94-e6332e26fa33
-- title:
--   De Giorgi: bilin Form Integrand Of Coeff smul right
-- statement:
--   The bilinear-form integrand is homogeneous in the right slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L316-L324
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L316-L324

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.bilinFormIntegrandOfCoeff_smul_right
    {Ω : Set E} {u v : E → ℝ} (c : ℝ)
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormIntegrandOfCoeff A hu (hv.smul c) =
      fun x => c * bilinFormIntegrandOfCoeff A hu hv x := by sorry
