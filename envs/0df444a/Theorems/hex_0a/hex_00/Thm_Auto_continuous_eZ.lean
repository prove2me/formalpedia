-- Prove2me | Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
-- name    : Auto.continuous_eZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:39.887734+00:00
-- url     : https://prove2.me/theorems/0a002ea7-0307-5903-8809-b90a522383d3
-- title:
--   Auto: continuous e Z
-- statement:
--   The Auto construction uses the continuous e Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L59-L60
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L59-L60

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

theorem Auto.continuous_eZ (k : ℤ) : Continuous (eZ k) := by sorry
