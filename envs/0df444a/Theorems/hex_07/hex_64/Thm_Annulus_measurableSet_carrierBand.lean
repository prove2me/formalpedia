-- Prove2me | Theorems.hex_07.hex_64.Thm_Annulus_measurableSet_carrierBand
-- name    : Annulus.measurableSet_carrierBand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:27.021878+00:00
-- url     : https://prove2.me/theorems/07644d65-2cba-5dfd-aa74-8be630159ceb
-- title:
--   Annulus: measurable Set carrier Band
-- statement:
--   The Annulus construction uses the measurable Set carrier Band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L57-L63
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L57-L63

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.measurableSet_carrierBand (Q : Plank) (σ h : ℝ) : MeasurableSet (carrierBand Q σ h) := by sorry
