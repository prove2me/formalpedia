-- Prove2me | Theorems.hex_18.hex_36.Thm_Annulus_Plank_eq_crossPt
-- name    : Annulus.Plank.eq_crossPt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:45.812226+00:00
-- url     : https://prove2.me/theorems/18364438-54b6-53d1-b377-6e3c2087a01e
-- title:
--   Plank: eq cross Pt
-- statement:
--   Uniqueness of the crossing point.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L213-L223
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L213-L223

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

theorem Annulus.Plank.eq_crossPt {P Q : Plank} (h : P.ang Q ≠ 0) {x : Plane} (hxP : x ∈ P.centerLine)
    (hxQ : x ∈ Q.centerLine) : x = P.crossPt Q := by sorry
