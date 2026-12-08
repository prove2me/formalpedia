-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.integrated_scale_tail_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:26:32.733472+00:00
-- url     : https://prove2.me/submissions/a0d9b609-6664-4943-b6ed-6d465381cd67

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W I : ℝ → ℝ) (q φ : ℝ) (hq : q ≠ 0) (hφ : φ ≠ 0)
    (hW : Tendsto W atTop atTop)
    (hS : Tendsto (fun x => 1+q*I x-(q/φ)*W x) atTop (𝓝 0)) :
    Tendsto (fun x => I x / W x) atTop (𝓝 φ⁻¹) := by
  let S (x : ℝ) := 1+q*I x-(q/φ)*W x
  have hw : Tendsto (fun x => (W x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hW
  have H := (((hS.sub_const 1).mul hw).div_const q).add_const φ⁻¹
  have H' : Tendsto (fun x => (S x-1)*(W x)⁻¹/q+φ⁻¹) atTop (𝓝 φ⁻¹) := by
    simpa [S] using H
  apply H'.congr'
  filter_upwards [hW.eventually_gt_atTop 0] with x hx
  dsimp [S]
  field_simp [hq,hφ,ne_of_gt hx] <;> ring
