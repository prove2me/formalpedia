-- Prove2me | solution 1 for DeGiorgi.divergenceRHSOfField_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:53:08.364616+00:00
-- url     : https://prove2.me/submissions/00c906fa-d115-44ba-b97b-9f752fdc311e

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_9e.hex_b2.Thm_DeGiorgi_divergenceRHSIntegrandOfField_smul
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {F : E → E} (c : ℝ) {v : E → ℝ}
    (hv : MemW1pWitness 2 v Ω) :
    divergenceRHSOfField F (hv.smul c) = c * divergenceRHSOfField F hv := by
  rw [divergenceRHSOfField, divergenceRHSIntegrandOfField_smul, integral_const_mul,
    divergenceRHSOfField]
  ring
end DeGiorgi
