-- Prove2me | Theorems.hex_11.hex_71.Thm_Besicovitch_Example_volume_inter_avoid_succ_le
-- name    : Besicovitch.Example.volume_inter_avoid_succ_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:06.807719+00:00
-- url     : https://prove2.me/theorems/1171ffa0-1b69-50b1-931d-66490600c6b6
-- title:
--   Example: volume inter avoid succ le
-- statement:
--   **One level of the recursion.** If `S ⊆ [0, 1]` meets every level-`M` cell in an
--   order-connected set, then avoiding the level-`M + 1` grid removes the fraction
--   `1 / ((M + 1) (L + 1))` of its measure, up to an error `4 * (1/2) ^ (M + 1)`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L236-L295
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L236-L295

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

theorem Besicovitch.Example.volume_inter_avoid_succ_le {L : ℝ} (hL : 0 ≤ L) (M : ℕ) {S : Set ℝ}
    (hS1 : S ⊆ Icc 0 1) (hS : ∀ i : ℤ, (S ∩ cell M i).OrdConnected) :
    (volume (S ∩ avoid L (M + 1))).toReal ≤
      (1 - 1 / (((M : ℝ) + 1) * (L + 1))) * (volume S).toReal + 4 * (1 / 2) ^ (M + 1) := by sorry
