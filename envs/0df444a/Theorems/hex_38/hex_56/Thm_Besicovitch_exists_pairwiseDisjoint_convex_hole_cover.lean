-- Prove2me | Theorems.hex_38.hex_56.Thm_Besicovitch_exists_pairwiseDisjoint_convex_hole_cover
-- name    : Besicovitch.exists_pairwiseDisjoint_convex_hole_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:45.30242+00:00
-- url     : https://prove2.me/theorems/3856a62b-7d11-5014-8c22-361c509ed8a4
-- title:
--   Besicovitch: exists pairwise Disjoint convex hole cover
-- statement:
--   A countable family of open holes with finite total diameter has a pairwise-disjoint
--   open convex enlargement without any increase in total diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/HoleMerging.lean#L547-L588
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/HoleMerging.lean#L547-L588

module
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Mathlib.Order.Partition.Finpartition
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open scoped ENNReal
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.exists_pairwiseDisjoint_convex_hole_cover (U : ℕ → Set E)
    (hUopen : ∀ i, IsOpen (U i))
    (hsum : (∑' i, Metric.ediam (U i)) ≠ ∞) :
    ∃ W : Set (Set E),
      W.Countable ∧ W.PairwiseDisjoint id ∧
        (∀ V : W, IsOpen (V : Set E) ∧
          Convex ℝ (V : Set E) ∧
          IsBounded (V : Set E)) ∧
        (⋃ i, U i) ⊆ ⋃ V : W, (V : Set E) ∧
        (∑' V : W, Metric.ediam (V : Set E)) ≤
          ∑' i, Metric.ediam (U i) := by sorry
