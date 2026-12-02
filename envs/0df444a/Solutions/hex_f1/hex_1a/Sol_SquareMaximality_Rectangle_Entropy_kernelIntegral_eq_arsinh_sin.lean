-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.kernelIntegral_eq_arsinh_sin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:01.933276+00:00
-- url     : https://prove2.me/submissions/a888bf96-502d-44ad-8592-9ba92cc50707

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution :
    kernelIntegral = (4 / Real.pi) *
      (∫ θ in (0 : ℝ)..Real.pi / 2, Real.arsinh (Real.sin θ)) := by
  have hcongr : kernelIntegral =
      ∫ x in (0 : ℝ)..1, 2 * Real.arsinh (Real.sin ((Real.pi / 2) * x)) := by
    rw [kernelIntegral]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    simpa only [halfSine] using
      kernel_eq_two_mul_arsinh_halfSine hx'
  rw [hcongr]
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have hscale := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ => 2 * Real.arsinh (Real.sin θ))
    (a := (0 : ℝ)) (b := 1) hpi
  simp only [smul_eq_mul] at hscale
  rw [hscale, intervalIntegral.integral_const_mul]
  field_simp [Real.pi_ne_zero]
  ring_nf
end SquareMaximality.Rectangle.Entropy
