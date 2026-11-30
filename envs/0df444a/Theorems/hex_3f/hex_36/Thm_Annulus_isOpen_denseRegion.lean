-- Prove2me | Theorems.hex_3f.hex_36.Thm_Annulus_isOpen_denseRegion
-- name    : Annulus.isOpen_denseRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:32.894774+00:00
-- url     : https://prove2.me/theorems/3f366058-c235-58af-9678-210cd6ae7468
-- title:
--   Annulus: is Open dense Region
-- statement:
--   The Annulus construction uses the is Open dense Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Vitali.lean#L26-L28
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Vitali.lean#L26-L28

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.isOpen_denseRegion (P : ι → Plank) (δ : ℝ) : IsOpen (denseRegion P δ) := by sorry
