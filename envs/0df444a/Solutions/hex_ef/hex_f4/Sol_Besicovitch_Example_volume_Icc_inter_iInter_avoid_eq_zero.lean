-- Prove2me | solution 1 for Besicovitch.Example.volume_Icc_inter_iInter_avoid_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:48.659391+00:00
-- url     : https://prove2.me/submissions/940fd148-07d1-40bd-ad37-1e9f21436047

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_6b.hex_4b.Thm_Besicovitch_Example_volume_ne_top_of_subset_Icc
public import Theorems.hex_cc.hex_56.Thm_Besicovitch_Example_volume_survivors_ne_top
public import Theorems.hex_eb.hex_b9.Thm_Besicovitch_Example_tendsto_volume_survivors

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    volume (Icc (0:ℝ) 1 ∩ ⋂ n : ℕ, avoid L (N + n)) = 0 := by
  have hsub : ∀ n, Icc (0:ℝ) 1 ∩ ⋂ n : ℕ, avoid L (N + n) ⊆ survivors L (N + 1) n := by
    intro n
    induction n with
    | zero => exact inter_subset_left
    | succ n ih =>
      show _ ⊆ survivors L (N + 1) n ∩ avoid L (N + 1 + n + 1)
      refine subset_inter ih fun x hx ↦ ?_
      have h := mem_iInter.mp hx.2 (n + 2)
      rwa [show N + 1 + n + 1 = N + (n + 2) by omega]
  have hfin : volume (Icc (0:ℝ) 1 ∩ ⋂ n : ℕ, avoid L (N + n)) ≠ ⊤ :=
    volume_ne_top_of_subset_Icc inter_subset_left
  have hle : ∀ n, (volume (Icc (0:ℝ) 1 ∩ ⋂ n : ℕ, avoid L (N + n))).toReal ≤
      (volume (survivors L (N + 1) n)).toReal := fun n ↦
    ENNReal.toReal_mono (volume_survivors_ne_top _ _ _) (measure_mono (hsub n))
  have h0 := ge_of_tendsto' (tendsto_volume_survivors hL (N := N + 1) (by omega)) hle
  have h0' : (volume (Icc (0:ℝ) 1 ∩ ⋂ n : ℕ, avoid L (N + n))).toReal = 0 :=
    le_antisymm h0 ENNReal.toReal_nonneg
  rcases (ENNReal.toReal_eq_zero_iff _).mp h0' with h | h
  · exact h
  · exact absurd h hfin
end Besicovitch.Example
