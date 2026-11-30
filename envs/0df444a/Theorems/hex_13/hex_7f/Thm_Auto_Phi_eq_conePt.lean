-- Prove2me | Theorems.hex_13.hex_7f.Thm_Auto_Phi_eq_conePt
-- name    : Auto.Phi_eq_conePt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:22.00823+00:00
-- url     : https://prove2.me/theorems/137f09b3-906c-5b75-bab4-d43448e72e46
-- title:
--   Auto: Phi eq cone Pt
-- statement:
--   The Auto construction uses the Phi eq cone Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L154-L157
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L154-L157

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

theorem Auto.Phi_eq_conePt (r t u : ℝ) (hr : r ≠ 0) : Phi r t u = conePt r t (u / r) := by sorry
