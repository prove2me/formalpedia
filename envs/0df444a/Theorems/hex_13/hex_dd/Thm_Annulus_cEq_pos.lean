-- Prove2me | Theorems.hex_13.hex_dd.Thm_Annulus_cEq_pos
-- name    : Annulus.cEq_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:20.498159+00:00
-- url     : https://prove2.me/theorems/13dd657a-a203-56f6-83e3-d26db61c4acb
-- title:
--   Annulus: c Eq pos
-- statement:
--   The Annulus construction uses the c Eq pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L211-L211
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/EqualWidth.lean#L211-L211

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.cEq_pos : 0 < cEq := by sorry
