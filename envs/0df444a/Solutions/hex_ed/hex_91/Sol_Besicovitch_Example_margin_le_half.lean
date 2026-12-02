-- Prove2me | solution 1 for Besicovitch.Example.margin_le_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:42.728539+00:00
-- url     : https://prove2.me/submissions/634c8a45-d255-4ac1-b730-e0a228ee54c4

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
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    margin L n ≤ cellLength n / 2 := by
  unfold margin
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos := cellLength_pos n
  have h2 : (2 : ℝ) ≤ 2 * n * (L + 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) hL]
  exact div_le_div_of_nonneg_left hpos.le (by norm_num) h2
end Besicovitch.Example
