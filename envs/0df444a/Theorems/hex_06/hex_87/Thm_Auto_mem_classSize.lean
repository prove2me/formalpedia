-- Prove2me | Theorems.hex_06.hex_87.Thm_Auto_mem_classSize
-- name    : Auto.mem_classSize
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:53:53.888676+00:00
-- url     : https://prove2.me/theorems/068720b6-f9f2-58ec-a5ec-957781e95f62
-- title:
--   Auto: mem class Size
-- statement:
--   The Auto construction uses the mem class Size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1965-L1968
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1965-L1968

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate

theorem Auto.mem_classSize {N r m : ℕ} (_hr : r < 11) :
    m < classSize N r ↔ r + 11 * m < N := by sorry
