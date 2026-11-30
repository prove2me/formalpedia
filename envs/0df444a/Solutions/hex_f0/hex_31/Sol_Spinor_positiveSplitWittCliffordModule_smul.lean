-- Prove2me | solution 1 for Spinor.positiveSplitWittCliffordModule_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:29:50.326871+00:00
-- url     : https://prove2.me/submissions/497c0063-8820-4ea5-b8c0-c724e1c9a98f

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
    (a : CliffordAlgebra.even Q) (x : positiveWittExterior (K := K) Q) :
    letI := positiveSplitWittCliffordModule (K := K) Q hQ hsplit
    a • x = positiveSplitWittCliffordAction (K := K) Q hQ hsplit a x := by
  exact HyperbolicPresentation.positiveChiralCliffordModule_smul
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit) (a := a) (x := x)
end Spinor
