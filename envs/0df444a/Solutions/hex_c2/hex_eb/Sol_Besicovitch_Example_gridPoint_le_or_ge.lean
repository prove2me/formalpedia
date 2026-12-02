-- Prove2me | solution 1 for Besicovitch.Example.gridPoint_le_or_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:22.42591+00:00
-- url     : https://prove2.me/submissions/2a842786-398c-449c-88f7-8479af8de230

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (m : ℕ) (k j : ℤ) :
    gridPoint m k ≤ j * cellLength m ∨ (j + 1) * cellLength m ≤ gridPoint m k := by
  unfold gridPoint
  have hpos := cellLength_pos m
  rcases le_or_gt k j with h | h
  · left; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hpos.le
  · right; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hpos.le
end Besicovitch.Example
