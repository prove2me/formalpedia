-- Prove2me | Theorems.hex_1c.hex_2a.Thm_Auto_intervalIntegrable_eZ
-- name    : Auto.intervalIntegrable_eZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:17:20.107168+00:00
-- url     : https://prove2.me/theorems/1c2ac480-f2cd-527c-981f-839819d215fa
-- title:
--   Auto: interval Integrable e Z
-- statement:
--   The Auto construction uses the interval Integrable e Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L62-L64
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L62-L64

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

theorem Auto.intervalIntegrable_eZ (k : ℤ) (a b : ℝ) :
    IntervalIntegrable (eZ k) volume a b := by sorry
