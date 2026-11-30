-- Prove2me | Theorems.hex_10.hex_5f.Thm_Annulus_hull_subset_strip
-- name    : Annulus.hull_subset_strip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:34.850135+00:00
-- url     : https://prove2.me/theorems/105f6def-d2ab-5b2a-a6f9-aa8b96cff63b
-- title:
--   Annulus: hull subset strip
-- statement:
--   The Annulus construction uses the hull subset strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L138-L163
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L138-L163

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

theorem Annulus.hull_subset_strip {P Q : Plank} {c : Plane} (hcP : c ∈ chord P) (hcQ : c ∈ chord Q) :
    hull P Q ⊆ closedBall 0 kRho ∩
      {x | |inner ℝ x P.n - P.mid| ≤ 2 * kRho * |inner ℝ (J P.n) Q.n|} := by sorry
