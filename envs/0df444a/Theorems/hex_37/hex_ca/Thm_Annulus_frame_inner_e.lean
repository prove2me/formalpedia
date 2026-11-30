-- Prove2me | Theorems.hex_37.hex_ca.Thm_Annulus_frame_inner_e
-- name    : Annulus.frame_inner_e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:10.739971+00:00
-- url     : https://prove2.me/theorems/37ca4dfa-1620-45da-a4b9-08703434833c
-- title:
--   Annulus: frame inner e
-- statement:
--   The Annulus construction uses the frame inner e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L107-L112
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L107-L112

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

theorem Annulus.frame_inner_e {c e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    inner ℝ (frame c e p - c) e = p.1 := by sorry
