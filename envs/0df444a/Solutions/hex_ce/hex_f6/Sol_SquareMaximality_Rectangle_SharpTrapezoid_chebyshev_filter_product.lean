-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.chebyshev_filter_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:41.519859+00:00
-- url     : https://prove2.me/submissions/d33f77d5-55c6-400f-91e5-527cc67f3f21

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_bb.hex_88.Thm_SquareMaximality_Rectangle_SharpTrapezoid_Chebyshev_eval_U_eq_cosine_product
import Theorems.hex_bc.hex_e6.Thm_SquareMaximality_Rectangle_SharpTrapezoid_two_mul_exp_neg_mul_sinh
import Theorems.hex_71.hex_65.Thm_SquareMaximality_Rectangle_SharpTrapezoid_two_mul_exp_neg_mul_cosh_sub_cos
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
theorem _root_.solution (n : ℕ) (z : ℝ) :
    (1 - Real.exp (-2 * z)) *
        ∏ k ∈ Finset.range n,
          (1 - 2 * Real.exp (-z) *
              Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) +
            Real.exp (-2 * z)) =
      1 - Real.exp (-2 * (((n : ℝ) + 1) * z)) := by
  let q : ℝ := Real.exp (-z)
  let root : ℕ → ℝ := fun k =>
    Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  have hfactor (k : ℕ) :
      1 - 2 * q * root k + Real.exp (-2 * z) =
        2 * q * (Real.cosh z - root k) := by
    dsimp only [q, root]
    exact (two_mul_exp_neg_mul_cosh_sub_cos z _).symm
  have hprod :
      (∏ k ∈ Finset.range n,
          (1 - 2 * q * root k + Real.exp (-2 * z))) =
        (2 * q) ^ n * ∏ k ∈ Finset.range n, (Real.cosh z - root k) := by
    calc
      (∏ k ∈ Finset.range n,
          (1 - 2 * q * root k + Real.exp (-2 * z))) =
          ∏ k ∈ Finset.range n, (2 * q) * (Real.cosh z - root k) := by
            apply Finset.prod_congr rfl
            intro k _hk
            exact hfactor k
      _ = (2 * q) ^ n * ∏ k ∈ Finset.range n, (Real.cosh z - root k) := by
            rw [Finset.prod_mul_distrib]
            simp
  have hcheb := Chebyshev.eval_U_eq_cosine_product n (Real.cosh z)
  change (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) =
    2 ^ n * ∏ k ∈ Finset.range n, (Real.cosh z - root k) at hcheb
  have hU := Polynomial.Chebyshev.U_real_cosh z (n : ℤ)
  have hU' :
      (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) * Real.sinh z =
        Real.sinh (((n : ℝ) + 1) * z) := by
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one] using hU
  have hqpow : q ^ (n + 1) = Real.exp (-(((n : ℝ) + 1) * z)) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    (1 - Real.exp (-2 * z)) *
        ∏ k ∈ Finset.range n,
          (1 - 2 * Real.exp (-z) *
              Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) +
            Real.exp (-2 * z)) =
        (2 * q * Real.sinh z) *
          ((2 * q) ^ n * ∏ k ∈ Finset.range n,
            (Real.cosh z - root k)) := by
              rw [two_mul_exp_neg_mul_sinh, hprod]
    _ = 2 * q ^ (n + 1) *
        ((2 ^ n * ∏ k ∈ Finset.range n, (Real.cosh z - root k)) *
          Real.sinh z) := by
            rw [mul_pow]
            ring
    _ = 2 * q ^ (n + 1) * Real.sinh (((n : ℝ) + 1) * z) := by
          rw [← hcheb, hU']
    _ = 2 * Real.exp (-(((n : ℝ) + 1) * z)) *
        Real.sinh (((n : ℝ) + 1) * z) := by rw [hqpow]
    _ = 1 - Real.exp (-2 * (((n : ℝ) + 1) * z)) :=
      two_mul_exp_neg_mul_sinh (((n : ℝ) + 1) * z)
end SquareMaximality.Rectangle.SharpTrapezoid
