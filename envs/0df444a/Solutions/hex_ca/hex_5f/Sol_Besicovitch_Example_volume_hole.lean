-- Prove2me | solution 1 for Besicovitch.Example.volume_hole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:22.859011+00:00
-- url     : https://prove2.me/submissions/53d013cc-280f-44ef-9b14-688405aa2b56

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
theorem _root_.solution (L : ℝ) (m : ℕ) (k : ℤ) :
    volume (hole L m k) = ENNReal.ofReal (2 * margin L m) := by
  rw [hole, Real.volume_Ioo]; congr 1; ring
end Besicovitch.Example
