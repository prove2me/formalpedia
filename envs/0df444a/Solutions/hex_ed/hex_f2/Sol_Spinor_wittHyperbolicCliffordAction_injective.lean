-- Prove2me | solution 1 for Spinor.wittHyperbolicCliffordAction_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:54.765828+00:00
-- url     : https://prove2.me/submissions/5000883c-d002-4b12-bf23-aa7f07a1025b

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Function.Injective (wittHyperbolicCliffordAction (K := K) Q e) := by
  exact hyperbolicCliffordAction_injective
    (K := K) (Q := Q) (W := Q.wittSubspace) e
end Spinor
