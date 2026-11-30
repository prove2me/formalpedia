-- Prove2me | solution 1 for Spinor.wittSplitSpinRepresentation_mem_evenWittExterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:47.653526+00:00
-- url     : https://prove2.me/submissions/d99495df-c483-42b2-8446-21c11b291b46

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel

set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    {g : spinGroup (QuadraticForm.dualProd K Q.wittSubspace)}
    {x : WittExteriorModel (K := K) Q} (hx : x ∈ evenWittExterior (K := K) Q) :
    wittSplitSpinRepresentation (K := K) Q g x ∈ evenWittExterior (K := K) Q := by
  exact splitSpinRepresentation_mem_evenExteriorSubmodule (K := K) (W := Q.wittSubspace) hx
end Spinor
