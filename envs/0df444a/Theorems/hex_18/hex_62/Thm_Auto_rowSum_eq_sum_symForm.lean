-- Prove2me | Theorems.hex_18.hex_62.Thm_Auto_rowSum_eq_sum_symForm
-- name    : Auto.rowSum_eq_sum_symForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:59:29.078711+00:00
-- url     : https://prove2.me/theorems/1862ca37-6e35-5bdb-8943-46eddf5bf137
-- title:
--   Auto: row Sum eq sum sym Form
-- statement:
--   The row sum of Lemma 2.2 is the full row sum of the symmetric form.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L532-L548
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L532-L548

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

theorem Auto.rowSum_eq_sum_symForm {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    rowSum f i x = ∑ j, symForm f i j x := by sorry
