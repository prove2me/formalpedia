-- Prove2me | solution 1 for DeGiorgi.bilinFormOfCoeff_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:52:40.19375+00:00
-- url     : https://prove2.me/submissions/5af69643-b585-43f3-8e01-5a457e25589e

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_3a.hex_ae.Thm_DeGiorgi_bilinFormIntegrandOfCoeff_smul_right
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u v : E → ℝ} (c : ℝ)
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormOfCoeff A hu (hv.smul c) = c * bilinFormOfCoeff A hu hv := by
  rw [bilinFormOfCoeff, bilinFormIntegrandOfCoeff_smul_right, integral_const_mul, bilinFormOfCoeff]
end DeGiorgi
