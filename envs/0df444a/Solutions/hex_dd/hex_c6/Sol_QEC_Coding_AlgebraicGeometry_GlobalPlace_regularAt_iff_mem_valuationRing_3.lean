-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.GlobalPlace.regularAt_iff_mem_valuationRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:31.174217+00:00
-- url     : https://prove2.me/submissions/2a66b80c-fe7e-46b4-b98b-46a59b6efeff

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold RegularAt; try unfold valuationRing; first | tauto | simp_all | grind | aesop)
