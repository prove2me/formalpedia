-- Prove2me | Theorems.hex_07.hex_1e.Thm_Auto_psi_nonneg
-- name    : Auto.psi_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:49:38.468375+00:00
-- url     : https://prove2.me/theorems/071e6ce7-92fb-517b-82af-b2a3f4e3135b
-- title:
--   Auto: psi nonneg
-- statement:
--   The Auto construction uses the psi nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L796-L799
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L796-L799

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

theorem Auto.psi_nonneg (x : ℝ) : 0 ≤ psi x := by sorry
