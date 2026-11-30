-- Prove2me | Theorems.hex_0c.hex_3e.Thm_Annulus_pieceFam_equalWidth
-- name    : Annulus.pieceFam_equalWidth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:41.121262+00:00
-- url     : https://prove2.me/theorems/0c3ec74b-7e67-51d4-8f8d-eea7e2dfe58c
-- title:
--   Annulus: piece Fam equal Width
-- statement:
--   The Annulus construction uses the piece Fam equal Width property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L171-L172
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L171-L172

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
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.pieceFam_equalWidth (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    EqualWidth (pieceFam P hw) w := by sorry
