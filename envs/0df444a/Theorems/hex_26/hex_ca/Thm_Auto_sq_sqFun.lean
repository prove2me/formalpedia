-- Prove2me | Theorems.hex_26.hex_ca.Thm_Auto_sq_sqFun
-- name    : Auto.sq_sqFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:42.61416+00:00
-- url     : https://prove2.me/theorems/26ca42fe-8db5-5367-9fee-32fbb251563d
-- title:
--   Auto: sq sq Fun
-- statement:
--   The Auto construction uses the sq sq Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L396-L398
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L396-L398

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

theorem Auto.sq_sqFun {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    sqFun f x ^ 2 = ∑ n, ‖f n x‖ ^ 2 := by sorry
