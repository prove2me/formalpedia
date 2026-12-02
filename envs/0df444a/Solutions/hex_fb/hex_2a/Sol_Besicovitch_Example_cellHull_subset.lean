-- Prove2me | solution 1 for Besicovitch.Example.cellHull_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:28.430311+00:00
-- url     : https://prove2.me/submissions/29b5a91c-3801-44a2-9a1b-205e11bde467

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (U : Set ℝ) : cellHull n U ⊆ U := by
  intro x hx
  simp only [cellHull, mem_iUnion, mem_setOf_eq, exists_prop] at hx
  obtain ⟨i, hi, hx⟩ := hx
  exact hi hx
end Besicovitch.Example
