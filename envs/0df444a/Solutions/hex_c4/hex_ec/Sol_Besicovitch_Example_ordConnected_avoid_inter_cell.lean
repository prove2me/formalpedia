-- Prove2me | solution 1 for Besicovitch.Example.ordConnected_avoid_inter_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:05.250499+00:00
-- url     : https://prove2.me/submissions/4554cf4e-efbc-4f6e-b510-64846302fbee

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Theorems.hex_a0.hex_d5.Thm_Besicovitch_Example_gridPoint_eq_gridPoint
public import Theorems.hex_c2.hex_eb.Thm_Besicovitch_Example_gridPoint_le_or_ge
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) {n m : ℕ} (hnm : n ≤ m) (j : ℤ) :
    (avoid L n ∩ cell m j).OrdConnected := by
  refine ⟨fun x hx z hz y hy ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · -- the grid point lies to the left of `x` or to the right of `z`
    obtain ⟨k, hk⟩ := gridPoint_eq_gridPoint hnm i
    have hx1 := hx.1 i
    have hz1 := hz.1 i
    have hxc := hx.2; have hzc := hz.2
    simp only [cell, mem_Ico] at hxc hzc
    rcases hy with ⟨hxy, hyz⟩
    rcases gridPoint_le_or_ge m k j with h | h <;> rw [← hk] at h
    · -- `p ≤ j α ≤ x ≤ y`, so `|y - p| ≥ |x - p|`
      have : gridPoint n i ≤ x := h.trans hxc.1
      rw [abs_of_nonneg (by linarith)] at hx1 ⊢
      linarith
    · -- `y ≤ z < (j+1) α ≤ p`, so `|y - p| ≥ |z - p|`
      have : z ≤ gridPoint n i := hzc.2.le.trans h
      rw [abs_of_nonpos (by linarith)] at hz1 ⊢
      linarith
  · exact ordConnected_Ico.out hx.2 hz.2 hy
end Besicovitch.Example
