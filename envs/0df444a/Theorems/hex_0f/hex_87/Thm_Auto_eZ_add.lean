-- Prove2me | Theorems.hex_0f.hex_87.Thm_Auto_eZ_add
-- name    : Auto.eZ_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:59.97957+00:00
-- url     : https://prove2.me/theorems/0f87acf1-4270-5abd-983c-a4726a63356c
-- title:
--   Auto: e Z add
-- statement:
--   The Auto construction uses the e Z add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L86-L90
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L86-L90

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

theorem Auto.eZ_add (k k' : ℤ) (θ : ℝ) : eZ (k + k') θ = eZ k θ * eZ k' θ := by sorry
