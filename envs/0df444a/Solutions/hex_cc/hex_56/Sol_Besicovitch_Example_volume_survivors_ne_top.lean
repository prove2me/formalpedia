-- Prove2me | solution 1 for Besicovitch.Example.volume_survivors_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:53.66135+00:00
-- url     : https://prove2.me/submissions/9f99dcab-3557-4783-9b92-0f77c517bd76

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_6b.hex_4b.Thm_Besicovitch_Example_volume_ne_top_of_subset_Icc
public import Theorems.hex_f2.hex_8a.Thm_Besicovitch_Example_survivors_subset_Icc

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (N n : ℕ) : volume (survivors L N n) ≠ ⊤ :=
  volume_ne_top_of_subset_Icc (survivors_subset_Icc L N n)
end Besicovitch.Example
