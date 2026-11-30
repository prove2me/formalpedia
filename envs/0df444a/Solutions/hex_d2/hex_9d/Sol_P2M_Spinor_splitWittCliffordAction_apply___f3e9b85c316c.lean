-- Prove2me | solution 1 for P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:29:58.071771+00:00
-- url     : https://prove2.me/submissions/62c0c528-4643-447d-8e56-663479751789

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (v : V) (x : WittExteriorModel (K := K) Q) :
    splitWittCliffordAction (K := K) Q hQ hsplit (CliffordAlgebra.ι Q v) x =
      splitGeneratorAction (K := K) Q.wittSubspace
        ((splitWittPresentation (K := K) Q hQ hsplit).iso v) x := by
  exact HyperbolicPresentation.cliffordAction_apply_ι
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit) v x
end Spinor
