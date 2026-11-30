-- Prove2me | Theorems.hex_44.hex_e5.Thm_Annulus_norm_neg_smul_J
-- name    : Annulus.norm_neg_smul_J
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:26.118819+00:00
-- url     : https://prove2.me/theorems/44e5097a-27cf-5417-b3f9-de003bf5d589
-- title:
--   Annulus: norm neg smul J
-- statement:
--   The Annulus construction uses the norm neg smul J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L295-L298
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L295-L298

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.norm_neg_smul_J {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {n : Plane} (hn : ‖n‖ = 1) :
    ‖-σ • J n‖ = 1 := by sorry
