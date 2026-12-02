-- Prove2me | solution 1 for Besicovitch.Example.abs_squareWave_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:53.038921+00:00
-- url     : https://prove2.me/submissions/3a3775ee-d487-440e-b2ed-cb3fa588e8a4

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_b8.hex_ad.Thm_Besicovitch_Example_abs_squareWave

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (x y : ℝ) :
    |squareWave n x - squareWave n y| ≤ 2 * jumpHeight n := by
  calc |squareWave n x - squareWave n y| ≤ |squareWave n x| + |squareWave n y| := abs_sub _ _
    _ = 2 * jumpHeight n := by rw [abs_squareWave, abs_squareWave]; ring
end Besicovitch.Example
