-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorNormUnit_sq_spinorNormClass_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:55:55.392463+00:00
-- url     : https://prove2.me/submissions/f7783070-3cb9-4123-b6e7-cf64ddd89f23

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
theorem _root_.solution
    (Q : QuadraticForm R M) (m : InvertibleQuadraticVector Q) :
    ((cliffordInvertibleVectorNormUnit Q m ^ 2 : Rˣ) :
      Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  exact ⟨cliffordInvertibleVectorNormUnit Q m, rfl⟩
end Spinor
