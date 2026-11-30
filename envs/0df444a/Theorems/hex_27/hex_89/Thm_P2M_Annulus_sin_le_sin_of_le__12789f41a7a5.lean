-- Prove2me | Theorems.hex_27.hex_89.Thm_P2M_Annulus_sin_le_sin_of_le__12789f41a7a5
-- name    : P2M_Annulus_sin_le_sin_of_le__12789f41a7a5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:54.13445+00:00
-- url     : https://prove2.me/theorems/27898721-b4e7-5412-a0c0-79474a5f2889
-- title:
--   P2 M Annulus sin le sin of le  12789f41a7a5: P2 M Annulus sin le sin of le  12789f41a7a5
-- statement:
--   The P2 M Annulus sin le sin of le  12789f41a7a5 construction uses the P2 M Annulus sin le sin of le  12789f41a7a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L70-L72
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L70-L72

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

theorem P2M_Annulus_sin_le_sin_of_le__12789f41a7a5 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    Real.sin x ≤ Real.sin y := by sorry

alias «Annulus».«sin_le_sin_of_le'» := P2M_Annulus_sin_le_sin_of_le__12789f41a7a5
