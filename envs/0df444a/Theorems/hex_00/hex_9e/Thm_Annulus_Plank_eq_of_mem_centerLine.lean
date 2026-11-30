-- Prove2me | Theorems.hex_00.hex_9e.Thm_Annulus_Plank_eq_of_mem_centerLine
-- name    : Annulus.Plank.eq_of_mem_centerLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:48.69697+00:00
-- url     : https://prove2.me/theorems/009e417f-e909-5f19-911b-9ec68e512d7f
-- title:
--   Plank: eq of mem center Line
-- statement:
--   On the center line, a point is determined by its coordinate along the line.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L164-L168
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L164-L168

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
open Annulus.Plank

theorem Annulus.Plank.eq_of_mem_centerLine {P : Plank} {x : Plane} (hx : x ∈ P.centerLine) :
    x = P.mid • P.n + inner ℝ x (J P.n) • J P.n := by sorry
