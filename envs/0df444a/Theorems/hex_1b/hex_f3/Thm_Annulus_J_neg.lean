-- Prove2me | Theorems.hex_1b.hex_f3.Thm_Annulus_J_neg
-- name    : Annulus.J_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:09.798304+00:00
-- url     : https://prove2.me/theorems/1bf3eabd-4cfb-555d-9948-6082502a00f1
-- title:
--   Annulus: J neg
-- statement:
--   The Annulus construction uses the J neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L63-L64
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L63-L64

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.J_neg (x : Plane) : J (-x) = -J x := by sorry
