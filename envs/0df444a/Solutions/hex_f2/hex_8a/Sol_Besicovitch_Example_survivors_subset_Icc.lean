-- Prove2me | solution 1 for Besicovitch.Example.survivors_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:01.243903+00:00
-- url     : https://prove2.me/submissions/acff649f-b866-4b0b-80d4-084ccc4f122d

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (N : ℕ) (n : ℕ) : survivors L N n ⊆ Icc 0 1 := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact inter_subset_left.trans ih
end Besicovitch.Example
