-- Prove2me | solution 1 for SquareMaximality.Rectangle.Bulk.tendsto_spectralBase_div_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:14:17.473994+00:00
-- url     : https://prove2.me/submissions/2b4e18be-0b99-4a3f-ac0b-81f6bdb41c28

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
import Theorems.hex_76.hex_54.Thm_SquareMaximality_Rectangle_AnalyticInputs_alpha_pos
import Theorems.hex_71.hex_aa.Thm_SquareMaximality_Rectangle_Kernel_kernel_le_two_alpha
import Theorems.hex_ce.hex_69.Thm_SquareMaximality_Rectangle_Kernel_kernel_nonneg
import Theorems.hex_2a.hex_ec.Thm_SquareMaximality_Rectangle_Product_kernel_pos_of_mem_Ico
import Theorems.hex_bc.hex_42.Thm_SquareMaximality_Rectangle_Product_tanh_half_pos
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
private theorem half_le_tanh {z : ℝ} (hz0 : 0 ≤ z) (hzalpha : z ≤ alpha) :
    z / 2 ≤ Real.tanh z := by
  have habs : |z| ≤ |alpha| := by
    rw [abs_of_nonneg hz0, abs_of_pos alpha_pos]
    exact hzalpha
  have hcoshAlpha : Real.cosh alpha = Real.sqrt 2 := by
    rw [alpha, Real.cosh_arsinh]
    norm_num
  have hsqrt : Real.sqrt 2 ≤ (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hcosh : Real.cosh z ≤ 2 :=
    (Real.cosh_le_cosh.mpr habs).trans (by rw [hcoshAlpha]; exact hsqrt)
  have hsinh : z ≤ Real.sinh z := Real.self_le_sinh_iff.mpr hz0
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos z)]
  nlinarith
private theorem tanh_kernel_lower {a j : ℕ} (ha : 0 < a)
    (hj : j ∈ Finset.Ico 1 a) :
    (alpha / 2) / (a : ℝ) ≤
      Real.tanh (kernel ((j : ℝ) / (a : ℝ)) / 2) := by
  rw [Finset.mem_Ico] at hj
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have hratio0 : (0 : ℝ) ≤ (j : ℝ) / (a : ℝ) := by positivity
  have hratio1 : (j : ℝ) / (a : ℝ) ≤ 1 := by
    rw [div_le_one₀ haR]
    exact_mod_cast Nat.le_of_lt hj.2
  have hk0 : 0 ≤ kernel ((j : ℝ) / (a : ℝ)) := kernel_nonneg _
  have hkUpper := kernel_le_two_alpha hratio0 hratio1
  have htanh := half_le_tanh (z := kernel ((j : ℝ) / (a : ℝ)) / 2)
    (div_nonneg hk0 (by norm_num)) (by linarith)
  have hkLower := kernel_chord_lower_real hratio0 hratio1
  have hjScale : alpha / (a : ℝ) ≤
      alpha * ((j : ℝ) / (a : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hjR alpha_pos.le
    calc
      alpha / (a : ℝ) = alpha * 1 / (a : ℝ) := by ring
      _ ≤ alpha * (j : ℝ) / (a : ℝ) :=
        (div_le_div_iff_of_pos_right haR).mpr (by simpa using this)
      _ = alpha * ((j : ℝ) / (a : ℝ)) := by ring
  have hkScaled : 2 * (alpha / (a : ℝ)) ≤
      kernel ((j : ℝ) / (a : ℝ)) := by
    nlinarith [hjScale, hkLower]
  calc
    (alpha / 2) / (a : ℝ) ≤
        (kernel ((j : ℝ) / (a : ℝ)) / 2) / 2 := by
      calc
        (alpha / 2) / (a : ℝ) = (2 * (alpha / (a : ℝ))) / 4 := by ring
        _ ≤ kernel ((j : ℝ) / (a : ℝ)) / 4 := by
          exact div_le_div_of_nonneg_right hkScaled (by norm_num)
        _ = (kernel ((j : ℝ) / (a : ℝ)) / 2) / 2 := by ring
    _ ≤ Real.tanh (kernel ((j : ℝ) / (a : ℝ)) / 2) := htanh
private theorem spectralBase_lower {a : ℕ} (ha : 0 < a) :
    spectralLower a ≤ spectralBase a := by
  have hsum : ((a - 1 : ℕ) : ℝ) * Real.log ((alpha / 2) / (a : ℝ)) ≤
      ∑ j ∈ Finset.Ico 1 a,
        Real.log (Real.tanh (kernel ((j : ℝ) / (a : ℝ)) / 2)) := by
    calc
      ((a - 1 : ℕ) : ℝ) * Real.log ((alpha / 2) / (a : ℝ)) =
          ∑ _j ∈ Finset.Ico 1 a, Real.log ((alpha / 2) / (a : ℝ)) := by
        simp [Nat.card_Ico, Nat.cast_sub (show 1 ≤ a from ha)]
      _ ≤ ∑ j ∈ Finset.Ico 1 a,
          Real.log (Real.tanh (kernel ((j : ℝ) / (a : ℝ)) / 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.log_le_log
        · exact div_pos (div_pos alpha_pos (by norm_num)) (by exact_mod_cast ha)
        · exact tanh_kernel_lower ha hj
  rw [spectralLower, spectralBase]
  exact add_le_add le_rfl hsum
private theorem spectralBase_nonpos {a : ℕ} (ha : 0 < a) :
    spectralBase a ≤ 0 := by
  have haOne : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hfirst : Real.log (a : ℝ)⁻¹ ≤ 0 := by
    rw [Real.log_inv]
    linarith [Real.log_nonneg haOne]
  have hsum : (∑ j ∈ Finset.Ico 1 a,
      Real.log (Real.tanh (kernel ((j : ℝ) / (a : ℝ)) / 2))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hpos := Product.tanh_half_pos (Product.kernel_pos_of_mem_Ico ha hj)
    exact Real.log_nonpos hpos.le (Real.tanh_lt_one _).le
  rw [spectralBase]
  linarith
private theorem tendsto_spectralLower_div_sq :
    Tendsto (fun n : ℕ =>
      spectralLower (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
  let c : ℝ := alpha / 2
  have hc : c ≠ 0 := ne_of_gt (div_pos alpha_pos (by norm_num))
  have hden : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    hden.inv_tendsto_atTop
  have hcdiv : Tendsto (fun n : ℕ => Real.log c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    hden.const_div_atTop _
  have hlogdiv : Tendsto
      (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hden
  have hlimit := hcdiv.sub (hcdiv.mul hinv) |>.sub hlogdiv
  have heq : (fun n : ℕ =>
      spectralLower (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) =
      fun n : ℕ => Real.log c / ((n : ℝ) + 1) -
        (Real.log c / ((n : ℝ) + 1)) * (((n : ℝ) + 1)⁻¹) -
        Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) := by
    funext n
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [spectralLower, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Real.log_inv, c]
    rw [Real.log_div hc hn]
    field_simp
    ring
  rw [heq]
  simpa only [zero_mul, sub_zero, zero_sub, neg_zero] using hlimit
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
theorem _root_.solution :
    Tendsto (fun n : ℕ =>
      spectralBase (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hnegLower := tendsto_spectralLower_div_sq.neg
  have hneg : Tendsto (fun n : ℕ =>
      -(spectralBase (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      have hbase := spectralBase_nonpos (a := n + 1) (by omega)
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hbase (by positivity))
    · intro n
      have hlower := spectralBase_lower (a := n + 1) (by omega)
      have hsq : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
      exact neg_le_neg ((div_le_div_iff_of_pos_right hsq).mpr hlower)
    · simpa only [neg_zero] using hnegLower
  have := hneg.neg
  simpa only [neg_zero, neg_neg] using this
end SquareMaximality.Rectangle.Bulk
