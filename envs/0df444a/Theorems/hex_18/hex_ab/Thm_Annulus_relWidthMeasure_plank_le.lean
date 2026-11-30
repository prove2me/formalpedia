-- Prove2me | Theorems.hex_18.hex_ab.Thm_Annulus_relWidthMeasure_plank_le
-- name    : Annulus.relWidthMeasure_plank_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:02.437617+00:00
-- url     : https://prove2.me/theorems/18abf153-13f2-5c6a-ae7f-0d282f15dade
-- title:
--   Annulus: rel Width Measure plank le
-- statement:
--   For an arbitrary plank, `μ(P) ≤ w(P) / 2` (reduction of the plank to `[-1,1]`).
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L257-L266
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L257-L266

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.relWidthMeasure_plank_le (P : Plank) :
    relWidthMeasure P.carrier ≤ ENNReal.ofReal (P.width / 2) := by sorry
