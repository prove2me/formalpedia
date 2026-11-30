-- Prove2me | solution 1 for Spinor.wittHyperbolicSpinRepresentation_mem_evenWittExterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:57.330183+00:00
-- url     : https://prove2.me/submissions/905885dd-bdf3-4e3d-97d8-731726cefe49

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
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    {g : spinGroup Q}
    {x : WittExteriorModel (K := K) Q} (hx : x ∈ evenWittExterior (K := K) Q) :
    wittHyperbolicSpinRepresentation (K := K) Q e g x ∈ evenWittExterior (K := K) Q := by
  exact hyperbolicSpinRepresentation_mem_evenExteriorSubmodule (K := K) (W := Q.wittSubspace) e hx
end Spinor
