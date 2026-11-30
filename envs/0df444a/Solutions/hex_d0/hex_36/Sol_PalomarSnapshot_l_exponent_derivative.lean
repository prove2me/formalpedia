-- Prove2me | solution 1 for PalomarSnapshot.l_exponent_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:28:16.307131+00:00
-- url     : https://prove2.me/submissions/5b459f6d-54c7-4d24-9236-4af6d16acd9b

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_72.hex_17.Thm_DirichletTransform_hasDerivAt_regCarlsonRSlit_L


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution (t : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : ∀ i, z i ∈ slitPlane) :
    HasDerivAt (fun s => regR s b z) (regL t b z) t := by
  exact DirichletTransform.hasDerivAt_regCarlsonRSlit_L t b hz
end PalomarSnapshot
