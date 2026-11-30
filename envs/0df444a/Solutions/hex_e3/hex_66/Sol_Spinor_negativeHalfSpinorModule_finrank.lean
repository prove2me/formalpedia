-- Prove2me | solution 1 for Spinor.negativeHalfSpinorModule_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:38:37.722872+00:00
-- url     : https://prove2.me/submissions/bffbd4a0-6523-4782-85c9-4e67bf68649e

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_9e.hex_b6.Thm_Spinor_finrank_oddWittExterior_of_hyperbolic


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
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) (hW : 0 < Q.wittIndex) :
    Module.finrank K (negativeHalfSpinorModule (K := K) Q) =
      2 ^ (Module.finrank K V / 2 - 1) := by
  rw [show (negativeHalfSpinorModule (K := K) Q) = oddWittExterior (K := K) Q from
    negativeWittExterior_eq_oddWittExterior Q]
  exact finrank_oddWittExterior_of_hyperbolic (K := K) Q hW
    (QuadraticForm.splitWittIsometryEquiv (K := K) Q hQ hsplit)
end Spinor
