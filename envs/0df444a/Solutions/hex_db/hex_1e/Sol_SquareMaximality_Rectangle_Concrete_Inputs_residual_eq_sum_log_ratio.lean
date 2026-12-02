-- Prove2me | solution 1 for SquareMaximality.Rectangle.Concrete.Inputs.residual_eq_sum_log_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:24.995757+00:00
-- url     : https://prove2.me/submissions/b0fb6cfb-dc8d-4d95-be85-bd6f7d3ec830

import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Algebra.Order.Field.GeomSum
import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Concrete
open SquareMaximality.Rectangle.Concrete.Inputs
variable {κ : ℝ} (h : Inputs κ)
namespace SquareMaximality.Rectangle.Concrete.Inputs
theorem _root_.solution (h : Inputs κ) {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    residual a t =
      ∑ j ∈ Finset.Ico 1 a,
        Real.log
          ((1 - Real.exp (-2 * ((t + 1 : ℕ) : ℝ) *
              kernel ((j : ℝ) / (a : ℝ)))) /
            (1 - Real.exp (-2 * (t : ℝ) *
              kernel ((j : ℝ) / (a : ℝ))))) := by
  simp only [residual, residualPotential, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hjmem
  rw [Finset.mem_Ico] at hjmem
  have hk := h.kernel_pos ha hjmem.1 hjmem.2
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hden : 1 - Real.exp
      (-2 * (t : ℝ) * kernel ((j : ℝ) / (a : ℝ))) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith
  have hnum : 1 - Real.exp
      (-2 * ((t + 1 : ℕ) : ℝ) * kernel ((j : ℝ) / (a : ℝ))) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, Real.exp_lt_one_iff]
    push_cast
    nlinarith
  exact (Real.log_div hnum hden).symm
end SquareMaximality.Rectangle.Concrete.Inputs
