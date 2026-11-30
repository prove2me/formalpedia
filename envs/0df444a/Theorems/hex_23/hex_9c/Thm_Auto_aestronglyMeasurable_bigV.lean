-- Prove2me | Theorems.hex_23.hex_9c.Thm_Auto_aestronglyMeasurable_bigV
-- name    : Auto.aestronglyMeasurable_bigV
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:17:48.520015+00:00
-- url     : https://prove2.me/theorems/239ccef7-0c62-530e-8f52-951da40b2fe8
-- title:
--   Auto: aestrongly Measurable big V
-- statement:
--   `V` is measurable whenever the family is.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3152-L3158
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3152-L3158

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

theorem Auto.aestronglyMeasurable_bigV {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : AEStronglyMeasurable (fun x ↦ bigV f x) μ := by sorry
