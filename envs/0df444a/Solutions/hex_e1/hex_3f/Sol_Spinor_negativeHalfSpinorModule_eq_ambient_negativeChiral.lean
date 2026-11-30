-- Prove2me | solution 1 for Spinor.negativeHalfSpinorModule_eq_ambient_negativeChiral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:18.328364+00:00
-- url     : https://prove2.me/submissions/ea6f7cfd-a1ae-4fc5-9ca4-d53fe53fe124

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
theorem _root_.solution (Q : QuadraticForm K V) :
    negativeHalfSpinorModule (K := K) Q =
      negativeChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace) :=
  rfl
end Spinor
