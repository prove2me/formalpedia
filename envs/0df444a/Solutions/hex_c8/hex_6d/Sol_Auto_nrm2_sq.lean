-- Prove2me | solution 1 for Auto.nrm2_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:41:17.737728+00:00
-- url     : https://prove2.me/submissions/0a57eb04-51f5-4dbb-9bdd-5e285bc96f3e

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
theorem _root_.solution (μ : Measure α) (h : α → ℝ) : nrm2 μ h ^ 2 = ∫ x, h x ^ 2 ∂μ := by
  rw [nrm2, ← Real.rpow_natCast ((∫ x, h x ^ 2 ∂μ) ^ ((1:ℝ)/2)) 2,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num
end Auto
