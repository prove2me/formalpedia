-- Prove2me | Theorems.hex_16.hex_5a.Thm_Auto_orderedSuperorthogonal_phaseFamily
-- name    : Auto.orderedSuperorthogonal_phaseFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:09:53.968494+00:00
-- url     : https://prove2.me/theorems/165a8d08-8443-503a-8c17-a6f80ef64bd6
-- title:
--   Auto: ordered Superorthogonal phase Family
-- statement:
--   Hypothesis (1.2) is unchanged by a unimodular phase change.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2292-L2319
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2292-L2319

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

theorem Auto.orderedSuperorthogonal_phaseFamily {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (θ : ℝ) :
    OrderedSuperorthogonal μ (phaseFamily f θ) := by sorry
