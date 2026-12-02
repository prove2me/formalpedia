-- Prove2me | Theorems.hex_1b.hex_ff.Thm_Besicovitch_exists_rectifiable_pure_decomposition
-- name    : Besicovitch.exists_rectifiable_pure_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:28.652185+00:00
-- url     : https://prove2.me/theorems/1bff7a6e-e01c-5c16-8464-4ab2f3c6046c
-- title:
--   Besicovitch: exists rectifiable pure decomposition
-- statement:
--   Every finite measurable set is the disjoint union of a rectifiable part and a purely
--   unrectifiable part.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Decomposition.lean#L55-L127
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Decomposition.lean#L55-L127

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.IsLUB
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.exists_rectifiable_pure_decomposition [Nonempty X] {s : Set X}
    (hs : MeasurableSet s) (hfinite : μH[1] s < ∞) :
    ∃ r p : Set X,
      MeasurableSet r ∧ MeasurableSet p ∧ r ⊆ s ∧ p = s \ r ∧
        IsCountablyOneRectifiable r ∧ IsPurelyOneUnrectifiable p := by sorry
