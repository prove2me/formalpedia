-- Prove2me | Theorems.hex_08.hex_f3.Thm_Annulus_Plank_norm_crossPt_le
-- name    : Annulus.Plank.norm_crossPt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:54.686334+00:00
-- url     : https://prove2.me/theorems/08f3ea57-41ab-5812-82cd-ecd001fda3fe
-- title:
--   Plank: norm cross Pt le
-- statement:
--   The Plank construction uses the norm cross Pt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L199-L210
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L199-L210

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

theorem Annulus.Plank.norm_crossPt_le {P Q : Plank} (h : P.ang Q ≠ 0) :
    ‖P.crossPt Q‖ ≤ |P.mid| + (|Q.mid| + |P.mid|) / |inner ℝ (J P.n) Q.n| := by sorry
