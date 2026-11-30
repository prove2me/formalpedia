-- Prove2me | Theorems.hex_1e.hex_d0.Thm_Annulus_abs_inner_J_triangle
-- name    : Annulus.abs_inner_J_triangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:41.805133+00:00
-- url     : https://prove2.me/theorems/1ed096e9-69d0-5620-bfad-263c875d7259
-- title:
--   Annulus: abs inner J triangle
-- statement:
--   The Annulus construction uses the abs inner J triangle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L33-L47
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L33-L47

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

theorem Annulus.abs_inner_J_triangle {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (c : Plane)
    (hc : ‖c‖ = 1) :
    |inner ℝ (J a) c| ≤ |inner ℝ (J a) b| + |inner ℝ (J b) c| := by sorry
