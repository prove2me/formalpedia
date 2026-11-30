-- Prove2me | solution 1 for Spinor.cliffordVectorProduct_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:55:09.504304+00:00
-- url     : https://prove2.me/submissions/8a1a4225-e98e-4c84-ac7c-478d9e0fa44f

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_3f.hex_ba.Thm_Spinor_cliffordVectorProduct_nil
import Theorems.hex_c5.hex_91.Thm_Spinor_cliffordVectorProduct_cons
attribute [local simp] Spinor.cliffordVectorProduct_nil
attribute [local simp] Spinor.cliffordVectorProduct_cons

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M) (l₁ l₂ : List M) :
    cliffordVectorProduct Q (l₁ ++ l₂) =
      cliffordVectorProduct Q l₁ * cliffordVectorProduct Q l₂ := by
  simp [cliffordVectorProduct, List.map_append]
end Spinor
