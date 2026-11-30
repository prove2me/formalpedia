-- Prove2me | solution 1 for Spinor.eq_algebraMap_of_forall_contractionAction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:35.554037+00:00
-- url     : https://prove2.me/submissions/ed5240a5-d63a-423d-a645-cfdc996aa5e4

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_75.hex_a6.Thm_Spinor_eq_algebraMap_repr_empty_of_forall_basisContraction_eq_zero

set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {I : Type*} [LinearOrder I]
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} [FiniteDimensional K W]
    {x : IsotropicExteriorModel (K := K) W}
    (hx : ∀ d : Module.Dual K W, contractionAction (K := K) W d x = 0) :
    ∃ c : K, x = algebraMap K _ c := by
  let b := Module.finBasis K W
  refine ⟨(b.ExteriorAlgebra.repr x) ∅, ?_⟩
  exact eq_algebraMap_repr_empty_of_forall_basisContraction_eq_zero
    (K := K) (V := V) (W := W) b (fun i => hx (b.coord i))
end Spinor
