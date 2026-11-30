-- Prove2me | Theorems.hex_45.hex_7a.Thm_Auto_psiPer_dilate
-- name    : Auto.psiPer_dilate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:42.295575+00:00
-- url     : https://prove2.me/theorems/457aad0a-2622-5d8e-82ed-b455eb036e74
-- title:
--   Auto: psi Per dilate
-- statement:
--   The Auto construction uses the psi Per dilate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L996-L1008
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L996-L1008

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
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff

theorem Auto.psiPer_dilate (s : ℕ) (w : ℝ) :
    psiPer s w = ((2:ℝ) ^ s) • psiPer 0 ((2:ℝ) ^ s * w) := by sorry
