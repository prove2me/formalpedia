-- Prove2me | Theorems.hex_26.hex_9a.Thm_Auto_sqFun_phase
-- name    : Auto.sqFun_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:20:16.923132+00:00
-- url     : https://prove2.me/theorems/269af89e-6538-543c-999e-fa0a21864ffa
-- title:
--   Auto: sq Fun phase
-- statement:
--   A phase change does not alter the square function.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L401-L405
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L401-L405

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

theorem Auto.sqFun_phase {N : ℕ} (f : Fin N → α → ℂ) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ = 1)
    (x : α) : sqFun (fun n y ↦ c n * f n y) x = sqFun f x := by sorry
