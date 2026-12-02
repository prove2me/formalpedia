-- Prove2me | solution 1 for SquareMaximality.walk_exists_first_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:58.356732+00:00
-- url     : https://prove2.me/submissions/8d40b39b-9b2d-4779-81ce-8f394a88a97f

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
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
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution
    {S : Finset Point} {u v : {p : Point // p ∈ S}}
    (w : (inducedGrid S).Walk u v) (x : ℤ)
    (hu : u.1.1 ≤ x) (hv : x ≤ v.1.1) :
    ∃ z ∈ w.support, z.1.1 = x := by
  induction w generalizing x with
  | @nil u =>
      exact ⟨u, by simp, le_antisymm hu hv⟩
  | @cons u v z huv w ih =>
      by_cases hux : u.1.1 = x
      · exact ⟨u, by simp, hux⟩
      have hux_lt : u.1.1 < x := lt_of_le_of_ne hu hux
      have hstep :
          (((u.1.1 + 1 = v.1.1) ∨ (v.1.1 + 1 = u.1.1)) ∧ u.1.2 = v.1.2) ∨
          (((u.1.2 + 1 = v.1.2) ∨ (v.1.2 + 1 = u.1.2)) ∧ u.1.1 = v.1.1) :=
        (manhattanDist_eq_one_iff u.1 v.1).mp huv
      by_cases hvx : v.1.1 = x
      · exact ⟨v, by simp, hvx⟩
      have hv_le : v.1.1 ≤ x := by
        rcases hstep with hstep | hstep <;> rcases hstep with ⟨hstep, hother⟩
        · rcases hstep with hstep | hstep <;> omega
        · omega
      obtain ⟨q, hq, hqx⟩ := ih x hv_le hv
      exact ⟨q, by simp [hq], hqx⟩
end SquareMaximality
