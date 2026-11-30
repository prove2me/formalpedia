-- Prove2me | Theorems.hex_42.hex_54.Thm_Auto_orderedSuperorthogonal_phaseChange
-- name    : Auto.orderedSuperorthogonal_phaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:42:04.124311+00:00
-- url     : https://prove2.me/theorems/4254e4a2-9221-5ac5-aa4b-c6f51185eb9f
-- title:
--   Auto: ordered Superorthogonal phase Change
-- statement:
--   The Auto construction uses the ordered Superorthogonal phase Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2536-L2563
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2536-L2563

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

theorem Auto.orderedSuperorthogonal_phaseChange {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (c : Fin N → ℂ) :
    OrderedSuperorthogonal μ (phaseChange f c) := by sorry
