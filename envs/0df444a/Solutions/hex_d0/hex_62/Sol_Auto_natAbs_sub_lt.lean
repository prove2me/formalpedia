-- Prove2me | solution 1 for Auto.natAbs_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:48:39.849894+00:00
-- url     : https://prove2.me/submissions/0763ae3c-86b4-44bb-9311-47d97242748b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (i j : Fin N) : ((i : ℤ) - (j : ℤ)).natAbs < N := by
  have h1 : (i : ℕ) < N := i.isLt
  have h2 : (j : ℕ) < N := j.isLt
  omega
end Auto
