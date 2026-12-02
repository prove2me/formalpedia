-- Prove2me | solution 1 for Besicovitch.Example.pairwiseDisjoint_hole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:47.025078+00:00
-- url     : https://prove2.me/submissions/54bd77ab-7037-48f5-8c04-967162a2f5a0

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_ed.hex_91.Thm_Besicovitch_Example_margin_le_half
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m) (I : Finset ℤ) :
    (I : Set ℤ).PairwiseDisjoint (hole L m) := by
  intro k _ k' _ hkk'
  have hμ := margin_le_half hL hm
  have hpos := cellLength_pos m
  show Disjoint (hole L m k) (hole L m k')
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [hole, gridPoint, mem_Ioo] at hx hx'
  have h1 : ((k : ℝ) - k') * cellLength m < 1 * cellLength m := by linarith
  have h2 : ((k' : ℝ) - k) * cellLength m < 1 * cellLength m := by linarith
  have h1' : (k : ℝ) - k' < 1 := lt_of_mul_lt_mul_right h1 hpos.le
  have h2' : (k' : ℝ) - k < 1 := lt_of_mul_lt_mul_right h2 hpos.le
  have h3 : k - k' < 1 := by exact_mod_cast h1'
  have h4 : k' - k < 1 := by exact_mod_cast h2'
  omega
end Besicovitch.Example
