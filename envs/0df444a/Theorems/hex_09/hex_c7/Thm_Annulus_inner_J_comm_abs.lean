-- Prove2me | Theorems.hex_09.hex_c7.Thm_Annulus_inner_J_comm_abs
-- name    : Annulus.inner_J_comm_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:12.919578+00:00
-- url     : https://prove2.me/theorems/09c7511c-e236-5613-afdb-62583694965e
-- title:
--   Annulus: inner J comm abs
-- statement:
--   The Annulus construction uses the inner J comm abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L49-L51
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L49-L51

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

theorem Annulus.inner_J_comm_abs (a b : Plane) : |inner ℝ (J a) b| = |inner ℝ (J b) a| := by sorry
