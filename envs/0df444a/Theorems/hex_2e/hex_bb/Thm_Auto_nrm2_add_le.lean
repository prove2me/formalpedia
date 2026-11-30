-- Prove2me | Theorems.hex_2e.hex_bb.Thm_Auto_nrm2_add_le
-- name    : Auto.nrm2_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:38:58.100332+00:00
-- url     : https://prove2.me/theorems/2ebb0c35-0607-4151-94e3-ef5d47c17dd0
-- title:
--   Auto: nrm2 add le
-- statement:
--   The triangle inequality in `L^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2490-L2506
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2490-L2506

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

theorem Auto.nrm2_add_le {μ : Measure α} {a b : α → ℝ}
    (ha : Integrable (fun x ↦ a x ^ 2) μ) (hb : Integrable (fun x ↦ b x ^ 2) μ)
    (hab : Integrable (fun x ↦ a x * b x) μ) :
    nrm2 μ (fun x ↦ a x + b x) ≤ nrm2 μ a + nrm2 μ b := by sorry
