-- Prove2me | Theorems.hex_47.hex_79.Thm_Annulus_bezdek_annulus_of_overlap
-- name    : Annulus.bezdek_annulus_of_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:05.860274+00:00
-- url     : https://prove2.me/theorems/477948c8-6164-504e-b2f9-8afdaaf96e86
-- title:
--   Annulus: bezdek annulus of overlap
-- statement:
--   Theorem 7.2 (Bezdek's annulus theorem), derived from the quantitative overlap theorem with
--   any positive constant `c`: there is `r_* > 0` such that every finite family of planks covering
--   the annulus `D \ r_* D` has total width at least `2`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L288-L410
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean#L288-L410

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.bezdek_annulus_of_overlap {c : ℝ} (hc : 0 < c) (hov : OverlapTheoremWith c) :
    ∃ rStar > 0, ∀ F : Finset Plank,
      unitDisk \ closedBall 0 rStar ⊆ ⋃ P ∈ F, P.carrier → 2 ≤ ∑ P ∈ F, P.width := by sorry
