-- Prove2me | solution 1 for QuadraticForm.wittIndex_le_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:26.562133+00:00
-- url     : https://prove2.me/submissions/166728b6-5db2-4d2d-bdbd-b04b8199a7a3

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace QuadraticForm
theorem _root_.solution (Q : QuadraticForm K V) :
    Q.wittIndex ≤ Module.finrank K V := by
  have hmem :
      Q.wittIndex ∈
        (Finset.range (Module.finrank K V + 1)).filter fun n =>
          ∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ Module.finrank K W = n := by
    simpa [wittIndex, isotropicFinranks] using Q.wittIndex_mem_isotropicFinranks
  exact Nat.lt_succ_iff.mp <| Finset.mem_range.mp <| (Finset.mem_filter.mp hmem).1
end QuadraticForm
