-- Prove2me | Theorems.hex_31.hex_a3.Thm_Besicovitch_Example_volume_cellHull
-- name    : Besicovitch.Example.volume_cellHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:31.938344+00:00
-- url     : https://prove2.me/theorems/31a30278-47de-5d5a-92b7-6c91d65b9aa9
-- title:
--   Example: volume cell Hull
-- statement:
--   The Example construction uses the volume cell Hull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L77-L82
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L77-L82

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

theorem Besicovitch.Example.volume_cellHull (n : ℕ) (U : Set ℝ) :
    volume (cellHull n U) = ∑' i : {i : ℤ // cell n i ⊆ U}, volume (cell n i) := by sorry
