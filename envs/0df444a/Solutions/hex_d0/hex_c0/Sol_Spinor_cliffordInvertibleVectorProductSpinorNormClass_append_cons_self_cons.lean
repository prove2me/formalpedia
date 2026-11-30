-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:01:25.636534+00:00
-- url     : https://prove2.me/submissions/7d999384-a3b3-42b9-adab-247971a6693a

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_9d.hex_1b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append
import Theorems.hex_b1.hex_7a.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution
    (Q : QuadraticForm R M) (l₁ l₂ : List (InvertibleQuadraticVector Q))
    (m : InvertibleQuadraticVector Q) :
    cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ m :: m :: l₂) =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) := by
  rw [cliffordInvertibleVectorProductSpinorNormClass_append,
    cliffordInvertibleVectorProductSpinorNormClass_append,
    cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons]
end Spinor
