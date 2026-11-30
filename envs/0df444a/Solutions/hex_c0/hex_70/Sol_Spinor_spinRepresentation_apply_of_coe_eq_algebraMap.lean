-- Prove2me | solution 1 for Spinor.spinRepresentation_apply_of_coe_eq_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:59:31.82836+00:00
-- url     : https://prove2.me/submissions/67b3b428-3ee2-443f-bc29-63ff65d2f0dc

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_d2.hex_58.Thm_Spinor_spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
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
    (hx : (x : CliffordAlgebra Q) = algebraMap R (CliffordAlgebra Q) r)
    (v : SpinorModule (R := R) (M := M) Q) :
    spinRepresentation Q x v = r • v := by
  simpa [Algebra.smul_def] using
    congrArg (fun f : Module.End R (SpinorModule (R := R) (M := M) Q) => f v)
      (spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap (Q := Q) x r hx)
end Spinor
