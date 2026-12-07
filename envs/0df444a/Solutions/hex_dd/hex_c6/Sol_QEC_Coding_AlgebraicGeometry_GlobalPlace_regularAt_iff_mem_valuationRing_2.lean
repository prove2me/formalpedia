-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.GlobalPlace.regularAt_iff_mem_valuationRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:52.585338+00:00
-- url     : https://prove2.me/submissions/a04c9d70-91f2-4cb2-981c-97d14bcdfb28

import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Definitions.hex_a7.hex_28.Def_QEC_Coding_AlgebraicGeometry_Places_GlobalPlace
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped WithZero
open QEC.Coding.AlgebraicGeometry.GlobalPlace
variable {k F : Type*}
variable [Field k] [Finite k] [Field F] [Algebra k F]
theorem solution (P : GlobalPlace k F) (f : F) :
    RegularAt P f ↔ f ∈ valuationRing P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
