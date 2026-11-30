-- Prove2me | solution 1 for P2M_Spinor_contractionAction___155983731a78
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:21.424208+00:00
-- url     : https://prove2.me/submissions/436fb025-42f2-44cf-9386-73e21ff7b0d0

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (W : Submodule K V) (d : Module.Dual K W) (w : W) :
    contractionAction (K := K) W d (ExteriorAlgebra.ι K w) = algebraMap K _ (d w) := by
  rw [contractionAction_apply]
  simp
end Spinor
