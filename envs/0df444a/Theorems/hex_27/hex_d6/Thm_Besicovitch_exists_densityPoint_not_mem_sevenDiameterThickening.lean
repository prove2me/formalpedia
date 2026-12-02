-- Prove2me | Theorems.hex_27.hex_d6.Thm_Besicovitch_exists_densityPoint_not_mem_sevenDiameterThickening
-- name    : Besicovitch.exists_densityPoint_not_mem_sevenDiameterThickening
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:16.366228+00:00
-- url     : https://prove2.me/theorems/27d69e31-c424-580c-9c37-415d045e4f82
-- title:
--   Besicovitch: exists density Point not mem seven Diameter Thickening
-- statement:
--   One may choose the point outside all seven-diameter enlargements to be a density point of the
--   compact core.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/DensityPoint.lean#L131-L175
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/DensityPoint.lean#L131-L175

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.exists_densityPoint_not_mem_sevenDiameterThickening
    {mu : Measure E}
    [IsFiniteMeasure mu] (hmu : IsStraightMeasure mu) {F : Set E}
    (hF : MeasurableSet F) {alpha : ℝ} (halpha : 0 < alpha)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hcountable : chosen.Countable) (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / 15) * mu F) {k : ℝ} (hk : 0 < k) :
    ∃ z ∈ F,
      (∀ V : chosen, z ∉ diameterThickening 7 (V : Set E)) ∧
      ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
        mu (Metric.ball z r \ F) < ENNReal.ofReal (k * r) := by sorry
