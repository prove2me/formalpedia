-- Prove2me | Theorems.hex_2d.hex_db.Thm_Besicovitch_tsum_ediam_badConvexSets_lt
-- name    : Besicovitch.tsum_ediam_badConvexSets_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:06.289509+00:00
-- url     : https://prove2.me/theorems/2ddb428b-29d6-5050-b169-42e3beee1a0e
-- title:
--   Besicovitch: tsum ediam bad Convex Sets lt
-- statement:
--   If the outside mass is less than `alpha / enlargement` times the retained mass, then the
--   diameter sum is less than `1 / enlargement` times the retained mass.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexPacking.lean#L95-L116
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexPacking.lean#L95-L116

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

theorem Besicovitch.tsum_ediam_badConvexSets_lt
    {mu : Measure E}
    {F : Set E}
    (hF : MeasurableSet F) {alpha enlargement : ℝ} (halpha : 0 < alpha)
    (henlargement : 0 < enlargement) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / enlargement) * mu F) :
    ∑' V : chosen, Metric.ediam (V : Set E) <
      ENNReal.ofReal (1 / enlargement) * mu F := by sorry
