-- Prove2me | Theorems.hex_1c.hex_93.Thm_Annulus_abs_inner_J_outN
-- name    : Annulus.abs_inner_J_outN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:10.548642+00:00
-- url     : https://prove2.me/theorems/1c93b914-cc23-546d-8538-1c3218bf2a8b
-- title:
--   Annulus: abs inner J out N
-- statement:
--   The Annulus construction uses the abs inner J out N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L56-L58
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L56-L58

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}

theorem Annulus.abs_inner_J_outN (P : ι → Plank) (A : Finset ι) (k : ι) (u : Plane) :
    |inner ℝ u (outN P A k)| = |inner ℝ u (P k).n| := by sorry
