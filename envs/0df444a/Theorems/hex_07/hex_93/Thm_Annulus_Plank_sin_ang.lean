-- Prove2me | Theorems.hex_07.hex_93.Thm_Annulus_Plank_sin_ang
-- name    : Annulus.Plank.sin_ang
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:12.036538+00:00
-- url     : https://prove2.me/theorems/0793c2ad-35ff-58f0-a8b6-e727093ffc61
-- title:
--   Plank: sin ang
-- statement:
--   The Plank construction uses the sin ang property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L265-L270
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L265-L270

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
open Annulus.Plank

theorem Annulus.Plank.sin_ang (P Q : Plank) : Real.sin (P.ang Q) = |inner ℝ (J P.n) Q.n| := by sorry
