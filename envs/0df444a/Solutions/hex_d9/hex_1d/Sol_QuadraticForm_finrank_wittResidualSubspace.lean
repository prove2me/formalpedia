-- Prove2me | solution 1 for QuadraticForm.finrank_wittResidualSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:51.554148+00:00
-- url     : https://prove2.me/submissions/5c75565b-745f-448c-91bf-bd1e9e05933d

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
import Theorems.hex_54.hex_f5.Thm_QuadraticForm_finrank_wittResidualSubspaceOfIsCompl

set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W U : Submodule K V}
namespace QuadraticForm
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    Module.finrank K Q.wittResidualSubspace = Module.finrank K V - 2 * Q.wittIndex := by
  rw [← Q.finrank_wittSubspace]
  exact finrank_wittResidualSubspaceOfIsCompl (K := K) (Q := Q) (W := Q.wittSubspace)
    (U := Q.wittSubspaceComplement) hQ Q.wittSubspace_isTotallyIsotropic
    Q.wittSubspaceComplement_isCompl
end QuadraticForm
