-- Prove2me | Theorems.hex_0c.hex_78.Thm_Auto_tenw_le_sub_capInterval
-- name    : Auto.tenw_le_sub_capInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:49.467515+00:00
-- url     : https://prove2.me/theorems/0c78c0fc-1ab1-510b-8e72-6ab2c5378879
-- title:
--   Auto: tenw le sub cap Interval
-- statement:
--   The Auto construction uses the tenw le sub cap Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L332-L336
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L332-L336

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

theorem Auto.tenw_le_sub_capInterval {w t t' : ℝ} (hw : 0 < w) (hsep : 11 * w ≤ |t - t'|) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t', 10 * w ≤ |s - s'| := by sorry
