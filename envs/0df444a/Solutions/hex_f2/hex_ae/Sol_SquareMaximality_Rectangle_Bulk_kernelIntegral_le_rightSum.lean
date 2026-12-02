-- Prove2me | solution 1 for SquareMaximality.Rectangle.Bulk.kernelIntegral_le_rightSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:14:16.729134+00:00
-- url     : https://prove2.me/submissions/11816953-a5ff-4b42-aa37-5a7f35f145ef

import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Mathlib.Analysis.SumIntegralComparisons
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_f1.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_adjacencyMultiplicity
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_19.hex_f8.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_degree
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_a4.hex_1e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_laplacian
import Theorems.hex_fe.hex_35.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_reducedLaplacian
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
import Theorems.hex_33.hex_c9.Thm_SquareMaximality_Rectangle_Kernel_kernel_monotoneOn
import Theorems.hex_cd.hex_97.Thm_SquareMaximality_Rectangle_Spectral_pathCosineBasis_apply
import Theorems.hex_e5.hex_9d.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineBasis_apply
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
attribute [local simp] SquareMaximality.Rectangle.Spectral.pathCosineBasis_apply
attribute [local simp] SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


section
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section
private theorem grid_zero (a : ℕ) : grid a 0 = 0 := by
  simp [grid]
private theorem grid_self {a : ℕ} (ha : 0 < a) : grid a a = 1 := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  simp [grid, ha0]
private theorem grid_step {a k : ℕ} (ha : 0 < a) :
    grid a (k + 1) - grid a k = (a : ℝ)⁻¹ := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  simp only [grid, Nat.cast_add, Nat.cast_one]
  rw [inv_eq_one_div]
  field_simp
  ring
private theorem grid_mono {a k : ℕ} (ha : 0 < a) :
    grid a k ≤ grid a (k + 1) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [grid, div_le_div_iff_of_pos_right haR]
  exact_mod_cast Nat.le_succ k
private theorem grid_mem_unit {a k : ℕ} (ha : 0 < a) (hk : k ≤ a) :
    grid a k ∈ Icc (0 : ℝ) 1 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  constructor
  · exact div_nonneg (Nat.cast_nonneg k) haR.le
  · rw [grid, div_le_one₀ haR]
    exact_mod_cast hk
private theorem kernel_cell_integral_le {a k : ℕ} (ha : 0 < a) (hk : k < a) :
    (∫ x in grid a k..grid a (k + 1), kernel x) ≤
      (a : ℝ)⁻¹ * kernel (grid a (k + 1)) := by
  have hka : k + 1 ≤ a := Nat.succ_le_iff.mpr hk
  have hleft := grid_mem_unit ha (Nat.le_of_lt hk)
  have hright := grid_mem_unit ha hka
  have hle := grid_mono (k := k) ha
  have hint : IntervalIntegrable kernel volume (grid a k) (grid a (k + 1)) :=
    kernel_intervalIntegrable.mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc hleft.1 hright.2)
  calc
    (∫ x in grid a k..grid a (k + 1), kernel x) ≤
        ∫ _x in grid a k..grid a (k + 1), kernel (grid a (k + 1)) := by
      apply intervalIntegral.integral_mono_on hle hint
        (intervalIntegrable_const)
      intro x hx
      exact kernel_monotoneOn
        ⟨hleft.1.trans hx.1, hx.2.trans hright.2⟩ hright hx.2
    _ = (a : ℝ)⁻¹ * kernel (grid a (k + 1)) := by
      rw [intervalIntegral.integral_const, grid_step ha]
      simp [smul_eq_mul]
end
end SquareMaximality.Rectangle.Bulk
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section
namespace SquareMaximality.Rectangle.Bulk
theorem _root_.solution {a : ℕ} (ha : 0 < a) :
    kernelIntegral ≤ (a : ℝ)⁻¹ *
      ∑ k ∈ Finset.range a, kernel (grid a (k + 1)) := by
  have hcells : ∀ k < a,
      IntervalIntegrable kernel volume (grid a k) (grid a (k + 1)) := by
    intro k hk
    have hleft := grid_mem_unit ha (Nat.le_of_lt hk)
    have hright := grid_mem_unit ha (Nat.succ_le_iff.mpr hk)
    exact kernel_intervalIntegrable.mono_set (by
      rw [uIcc_of_le (grid_mono (k := k) ha),
        uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc hleft.1 hright.2)
  rw [kernelIntegral, ← grid_zero a, ← grid_self ha,
    ← intervalIntegral.sum_integral_adjacent_intervals hcells]
  calc
    ∑ k ∈ Finset.range a, ∫ x in grid a k..grid a (k + 1), kernel x ≤
        ∑ k ∈ Finset.range a,
          (a : ℝ)⁻¹ * kernel (grid a (k + 1)) := by
      exact Finset.sum_le_sum fun k hk =>
        kernel_cell_integral_le ha (Finset.mem_range.mp hk)
    _ = (a : ℝ)⁻¹ * ∑ k ∈ Finset.range a,
        kernel (grid a (k + 1)) := by rw [Finset.mul_sum]
end SquareMaximality.Rectangle.Bulk
