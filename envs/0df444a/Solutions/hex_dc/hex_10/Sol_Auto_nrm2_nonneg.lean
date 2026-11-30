-- Prove2me | solution 1 for Auto.nrm2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:40:42.732917+00:00
-- url     : https://prove2.me/submissions/34779d67-bff0-439e-8fae-d4f1ed2b6e49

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
namespace Auto
theorem _root_.solution (μ : Measure α) (h : α → ℝ) : 0 ≤ nrm2 μ h :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
end Auto
