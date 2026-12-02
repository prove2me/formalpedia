-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.eigenRowProduct_eq_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:03:56.004632+00:00
-- url     : https://prove2.me/submissions/5097d83e-b4f7-4acc-a3d8-0b76852b907f

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_78.hex_b5.Thm_SquareMaximality_Rectangle_Product_Chebyshev_eval_U_eq_cosine_product
import Theorems.hex_fa.hex_ab.Thm_SquareMaximality_Rectangle_Product_cosh_kernel
import Theorems.hex_26.hex_24.Thm_SquareMaximality_Rectangle_Product_cosh_sub_one_eq_sinh_mul_tanh_half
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {a t j : ℕ} (ht : 0 < t) :
    eigenRowProduct a t j =
      2 * Real.sinh ((t : ℝ) * kernel ((j : ℝ) / (a : ℝ))) *
        Real.tanh (kernel ((j : ℝ) / (a : ℝ)) / 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  let z := kernel ((j : ℝ) / (a : ℝ))
  have hfactor (k : ℕ) :
      eigenvalue a (n + 1) j (k + 1) =
        2 * (Real.cosh z -
          Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
    simp only [eigenvalue, z]
    rw [cosh_kernel]
    congr 3
    all_goals push_cast; ring_nf
  have hzero : eigenvalue a (n + 1) j 0 = 2 * (Real.cosh z - 1) := by
    simp only [eigenvalue, z, Nat.cast_zero, zero_div, mul_zero, Real.cos_zero]
    rw [cosh_kernel]
  have hinterior :
      (∏ k ∈ Finset.range n, eigenvalue a (n + 1) j (k + 1)) =
        (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) := by
    calc
      (∏ k ∈ Finset.range n, eigenvalue a (n + 1) j (k + 1)) =
          ∏ k ∈ Finset.range n,
            2 * (Real.cosh z -
              Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
                apply Finset.prod_congr rfl
                intro k _hk
                exact hfactor k
      _ = 2 ^ n * ∏ k ∈ Finset.range n,
          (Real.cosh z -
            Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
              rw [Finset.prod_mul_distrib]
              simp
      _ = (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) :=
        (Chebyshev.eval_U_eq_cosine_product n (Real.cosh z)).symm
  have hU := Polynomial.Chebyshev.U_real_cosh z (n : ℤ)
  have hU' :
      (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) * Real.sinh z =
        Real.sinh (((n + 1 : ℕ) : ℝ) * z) := by
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one,
      Nat.cast_add, Nat.cast_one] using hU
  rw [eigenRowProduct, Finset.prod_range_succ', hzero, hinterior,
    cosh_sub_one_eq_sinh_mul_tanh_half]
  change (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh z) *
      (2 * (Real.sinh z * Real.tanh (z / 2))) =
    2 * Real.sinh (((n + 1 : ℕ) : ℝ) * z) * Real.tanh (z / 2)
  rw [← hU']
  ring
end SquareMaximality.Rectangle.Product
