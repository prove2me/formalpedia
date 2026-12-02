-- Prove2me | Theorems.hex_03.hex_a8.Thm_Besicovitch_Example_graphMap_image_Ico_subset
-- name    : Besicovitch.Example.graphMap_image_Ico_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:21.273793+00:00
-- url     : https://prove2.me/theorems/03a8c77a-c8b4-58ec-badb-3b3a571b141b
-- title:
--   Example: graph Map image Ico subset
-- statement:
--   The graph over `[a, b)` at level `n ≥ 1` is covered by `cellCount` cylinders.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Cover.lean#L62-L67
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Cover.lean#L62-L67

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.graphMap_image_Ico_subset {n : ℕ} (a b : ℝ) :
    graphMap '' Ico a b ⊆
      ⋃ k : Fin (cellCount n a b), graphMap '' cell n (cellIndex n a + k) := by sorry
