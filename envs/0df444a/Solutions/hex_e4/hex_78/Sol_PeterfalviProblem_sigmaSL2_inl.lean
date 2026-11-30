-- Prove2me | solution 1 for PeterfalviProblem.sigmaSL2_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:31:24.620144+00:00
-- url     : https://prove2.me/submissions/5e207213-20a2-45c8-868c-1cb1eef0867a

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
variable (q : ℕ)
namespace PeterfalviProblem
theorem _root_.solution (hq : q ≠ 0) (a : GaloisField 2 q) :
    sigmaSL2 q hq (SemidirectProduct.inl (Multiplicative.ofAdd a)) = SL2.upper a :=
  SemidirectProduct.lift_inl _ _ _ _
end PeterfalviProblem
