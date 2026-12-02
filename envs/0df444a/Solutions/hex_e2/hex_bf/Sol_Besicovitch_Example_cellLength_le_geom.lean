-- Prove2me | solution 1 for Besicovitch.Example.cellLength_le_geom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:27.302158+00:00
-- url     : https://prove2.me/submissions/b0759ae4-9bd9-4e1e-83ef-aa6cfc97c858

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
theorem _root_.solution (n : ℕ) : cellLength n ≤ (1 / 2) ^ n := by
  unfold cellLength
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow two_ne_zero n)
end Besicovitch.Example
