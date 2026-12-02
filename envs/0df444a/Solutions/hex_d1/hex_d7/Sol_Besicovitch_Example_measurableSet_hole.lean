-- Prove2me | solution 1 for Besicovitch.Example.measurableSet_hole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:22.391122+00:00
-- url     : https://prove2.me/submissions/470bcdc2-f605-42c7-82c2-dbded48dde9e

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
theorem _root_.solution (L : ℝ) (m : ℕ) (k : ℤ) : MeasurableSet (hole L m k) :=
  measurableSet_Ioo
end Besicovitch.Example
