-- Prove2me | Theorems.hex_09.hex_d1.Thm_Auto_aestronglyMeasurable_finsetSumReal
-- name    : Auto.aestronglyMeasurable_finsetSumReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:17:44.785136+00:00
-- url     : https://prove2.me/theorems/09d1c6c5-2eb4-524f-a6a9-2ba887cef920
-- title:
--   Auto: aestrongly Measurable finset Sum Real
-- statement:
--   Measurability of a finite sum of real-valued functions.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3142-L3149
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3142-L3149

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

theorem Auto.aestronglyMeasurable_finsetSumReal {ι : Type*} (s : Finset ι) {μ : Measure α}
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, g i x) μ := by sorry
