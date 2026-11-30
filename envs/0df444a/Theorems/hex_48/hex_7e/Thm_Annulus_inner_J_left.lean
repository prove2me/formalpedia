-- Prove2me | Theorems.hex_48.hex_7e.Thm_Annulus_inner_J_left
-- name    : Annulus.inner_J_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:16:08.018113+00:00
-- url     : https://prove2.me/theorems/487e628f-48bc-4918-9fcc-ed991a0a778b
-- title:
--   Annulus: inner J left
-- statement:
--   The Annulus construction uses the inner J left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L81-L82
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L81-L82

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

theorem Annulus.inner_J_left (x y : Plane) : inner ℝ (J x) y = -inner ℝ x (J y) := by sorry
