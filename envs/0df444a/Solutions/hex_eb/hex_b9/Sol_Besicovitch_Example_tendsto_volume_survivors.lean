-- Prove2me | solution 1 for Besicovitch.Example.tendsto_volume_survivors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:13.16264+00:00
-- url     : https://prove2.me/submissions/c89d8d70-ad42-4fc7-b22e-bce8f4f92bf5

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_b3.hex_22.Thm_Besicovitch_Example_volume_survivors_succ_le
public import Theorems.hex_8a.hex_48.Thm_Besicovitch_Example_tendsto_sum_one_div_atTop
public import Theorems.hex_6c.hex_37.Thm_Besicovitch_Example_tendsto_zero_of_recursive


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n ↦ (volume (survivors L N n)).toReal) atTop (𝓝 0) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine tendsto_zero_of_recursive (a := fun k : ℕ ↦ 1 / (((N : ℝ) + k) * (L + 1)))
    (e := fun k : ℕ ↦ 4 * (1 / 2) ^ k) (fun n ↦ ENNReal.toReal_nonneg)
    (fun k ↦ show (0 : ℝ) ≤ 1 / (((N : ℝ) + k) * (L + 1)) by positivity) (fun k ↦ ?_)
    (fun k ↦ show (0 : ℝ) ≤ 4 * (1 / 2) ^ k by positivity) (tendsto_sum_one_div_atTop hL hN)
    (summable_geometric_two.mul_left 4) (fun n ↦ ?_)
  · show 1 / (((N : ℝ) + k) * (L + 1)) ≤ 1
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_le_one (by positivity)]
    nlinarith
  · show (volume (survivors L N (n + 1))).toReal ≤
      (1 - 1 / (((N : ℝ) + ((n + 1 : ℕ) : ℝ)) * (L + 1))) *
        (volume (survivors L N n)).toReal + 4 * (1 / 2) ^ (n + 1)
    push_cast
    rw [← add_assoc]
    exact volume_survivors_succ_le hL N n
end Besicovitch.Example
