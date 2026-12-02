-- Prove2me | Theorems.hex_12.hex_37.Thm_Besicovitch_Example_cell_subset_of_mem
-- name    : Besicovitch.Example.cell_subset_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:29.422936+00:00
-- url     : https://prove2.me/theorems/123707c8-7287-5c61-862f-5f4e5f3b1866
-- title:
--   Example: cell subset of mem
-- statement:
--   A finer cell meeting a coarser one is contained in it.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L40-L45
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L40-L45

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.cell_subset_of_mem {m n : ℕ} (hmn : m ≤ n) {i j : ℤ} {x : ℝ}
    (hx : x ∈ cell n j) (hx' : x ∈ cell m i) : cell n j ⊆ cell m i := by sorry
