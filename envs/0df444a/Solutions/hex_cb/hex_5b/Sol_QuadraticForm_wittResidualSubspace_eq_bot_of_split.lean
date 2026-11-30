-- Prove2me | solution 1 for QuadraticForm.wittResidualSubspace_eq_bot_of_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:58:26.933704+00:00
-- url     : https://prove2.me/submissions/69ed6110-c825-487c-b7c2-c86dd4ef7316

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
import Theorems.hex_d9.hex_1d.Thm_QuadraticForm_finrank_wittResidualSubspace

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
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Q.wittResidualSubspace = ⊥ := by
  exact (Submodule.finrank_eq_zero).mp <| by
    have hdim := Q.finrank_wittResidualSubspace (K := K) hQ
    omega
end QuadraticForm
