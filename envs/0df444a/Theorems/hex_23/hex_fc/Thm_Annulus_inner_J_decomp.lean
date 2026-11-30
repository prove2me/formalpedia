-- Prove2me | Theorems.hex_23.hex_fc.Thm_Annulus_inner_J_decomp
-- name    : Annulus.inner_J_decomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:40.527147+00:00
-- url     : https://prove2.me/theorems/23fc1dd9-30ad-58e8-a466-1b2e742b1154
-- title:
--   Annulus: inner J decomp
-- statement:
--   `sin(C - A) = sin(B - A) cos(C - B) + cos(B - A) sin(C - B)` in vector form.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L27-L31
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L27-L31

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

theorem Annulus.inner_J_decomp {a b : Plane} (hb : ‖b‖ = 1) (c : Plane) :
    inner ℝ (J a) c = inner ℝ (J a) b * inner ℝ b c + inner ℝ a b * inner ℝ (J b) c := by sorry
