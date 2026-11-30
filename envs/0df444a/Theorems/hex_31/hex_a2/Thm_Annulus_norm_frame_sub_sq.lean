-- Prove2me | Theorems.hex_31.hex_a2.Thm_Annulus_norm_frame_sub_sq
-- name    : Annulus.norm_frame_sub_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:25.221504+00:00
-- url     : https://prove2.me/theorems/31a2bc0a-95ef-5429-b7c5-a5a8ca290ee3
-- title:
--   Annulus: norm frame sub sq
-- statement:
--   The Annulus construction uses the norm frame sub sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L122-L124
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L122-L124

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.norm_frame_sub_sq {c e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    ‖frame c e p - c‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by sorry
