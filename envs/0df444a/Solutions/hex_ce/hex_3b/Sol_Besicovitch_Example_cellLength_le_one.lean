-- Prove2me | solution 1 for Besicovitch.Example.cellLength_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:32.4355+00:00
-- url     : https://prove2.me/submissions/36c925f5-3d74-4f58-9eea-2c2f8f3d5722

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) : cellLength n ≤ 1 := by
  unfold cellLength; exact pow_le_one₀ (by norm_num) (by norm_num)
end Besicovitch.Example
