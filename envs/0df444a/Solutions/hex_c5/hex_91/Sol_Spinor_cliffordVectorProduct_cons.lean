-- Prove2me | solution 1 for Spinor.cliffordVectorProduct_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:54:41.873398+00:00
-- url     : https://prove2.me/submissions/0197a530-9910-42c7-bd24-0d3da824b448

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M) (m : M) (l : List M) :
    cliffordVectorProduct Q (m :: l) =
      CliffordAlgebra.ι Q m * cliffordVectorProduct Q l := rfl
end Spinor
