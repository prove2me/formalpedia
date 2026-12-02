-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.integral_gridPotentialSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:12:25.360432+00:00
-- url     : https://prove2.me/submissions/d5871e2b-335a-4eea-9ec1-2cc83baa7980

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_b5.hex_f5.Thm_SquareMaximality_Rectangle_SharpTrapezoid_gridPotentialSum_eq
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution {a : ℕ} (ha : 0 < a) :
    (∫ y in (0 : ℝ)..1, gridPotentialSum a y) =
      (a : ℝ) * (kernelIntegral - Real.log 2) +
        (a : ℝ) *
          ∫ y in (0 : ℝ)..1,
            scaledCorrection (a : ℝ) (kernel y) := by
  have haRne : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hkernelSub : IntervalIntegrable
      (fun y : ℝ => kernel y - Real.log 2) volume 0 1 :=
    kernel_intervalIntegrable.sub intervalIntegrable_const
  have hscaled := scaledCorrection_kernel_intervalIntegrable ha
  calc
    (∫ y in (0 : ℝ)..1, gridPotentialSum a y) =
        ∫ y in (0 : ℝ)..1,
          ((a : ℝ) * (kernel y - Real.log 2) +
            (a : ℝ) * scaledCorrection (a : ℝ) (kernel y)) := by
      apply intervalIntegral.integral_congr_codiscreteWithin
      filter_upwards [Filter.self_mem_codiscreteWithin (Ι (0 : ℝ) 1)]
        with y hy
      have hy' : y ∈ Ioc (0 : ℝ) 1 := by
        simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
      rw [gridPotentialSum_eq ha hy']
      unfold scaledCorrection
      field_simp [haRne]
    _ = (a : ℝ) * (kernelIntegral - Real.log 2) +
        (a : ℝ) *
          ∫ y in (0 : ℝ)..1,
            scaledCorrection (a : ℝ) (kernel y) := by
      rw [intervalIntegral.integral_add (hkernelSub.const_mul (a : ℝ))
          (hscaled.const_mul (a : ℝ)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub kernel_intervalIntegrable
          intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, kernelIntegral]
      ring
end SquareMaximality.Rectangle.SharpTrapezoid
