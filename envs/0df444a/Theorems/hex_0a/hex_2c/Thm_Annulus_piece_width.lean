-- Prove2me | Theorems.hex_0a.hex_2c.Thm_Annulus_piece_width
-- name    : Annulus.piece_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:08.570939+00:00
-- url     : https://prove2.me/theorems/0a2cfcb6-cc48-5012-9419-17adec7d9b18
-- title:
--   Annulus: piece width
-- statement:
--   The Annulus construction uses the piece width property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L59-L60
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L59-L60

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.piece_width (Q : Plank) {w : ℝ} (hw : 0 < w) (j : ℕ) : (piece Q hw j).width = w := by sorry
