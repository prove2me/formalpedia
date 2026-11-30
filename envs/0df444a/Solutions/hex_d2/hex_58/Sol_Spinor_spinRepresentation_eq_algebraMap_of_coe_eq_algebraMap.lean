-- Prove2me | solution 1 for Spinor.spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:59:08.655351+00:00
-- url     : https://prove2.me/submissions/8d3676cf-cadd-4bff-bf98-c9974e856798

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot


attribute [local simp] Spinor.spinRepresentation_apply

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution (x : spinGroup Q) (r : R)
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r) :
    spinRepresentation Q x =
      algebraMap R (Module.End R (SpinorModule (R := R) (M := M) Q)) r := by
  rw [spinRepresentation_apply, hx]
  exact (cliffordAction Q).commutes r
end Spinor
