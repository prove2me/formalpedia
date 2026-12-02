-- Prove2me | solution 1 for Besicovitch.Example.cell_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:52.574003+00:00
-- url     : https://prove2.me/submissions/c8f09438-4668-49d5-bc10-20a3fbab6033

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Theorems.hex_37.hex_ae.Thm_Besicovitch_Example_mem_cell_iff

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} {i j : ℤ} (h : i ≠ j) : Disjoint (cell n i) (cell n j) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_cell_iff] at hx hx'
  exact h (hx.symm.trans hx')
end Besicovitch.Example
