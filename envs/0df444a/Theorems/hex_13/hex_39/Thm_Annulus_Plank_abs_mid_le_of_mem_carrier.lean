-- Prove2me | Theorems.hex_13.hex_39.Thm_Annulus_Plank_abs_mid_le_of_mem_carrier
-- name    : Annulus.Plank.abs_mid_le_of_mem_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:54.082563+00:00
-- url     : https://prove2.me/theorems/13399ca4-3aff-5f8a-b084-9170b5aafca5
-- title:
--   Plank: abs mid le of mem carrier
-- statement:
--   The Plank construction uses the abs mid le of mem carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L174-L181
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L174-L181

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

theorem Annulus.Plank.abs_mid_le_of_mem_carrier {P : Plank} {x : Plane} (hx : x ∈ P.carrier) :
    |P.mid| ≤ ‖x‖ + P.width / 2 := by sorry
