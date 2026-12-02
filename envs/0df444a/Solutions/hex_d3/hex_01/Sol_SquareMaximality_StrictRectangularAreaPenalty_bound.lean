-- Prove2me | solution 1 for SquareMaximality.StrictRectangularAreaPenalty.bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:27.379069+00:00
-- url     : https://prove2.me/submissions/0f0a1c74-43c6-486d-8a61-fbd7afba5897

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_77.hex_ca.Def_SquareMaximality_Constants
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_49.hex_71.Thm_SquareMaximality_tauRect_comm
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
namespace SquareMaximality
namespace StrictRectangularAreaPenalty
theorem _root_.solution
    {κ : ℝ} (h : StrictRectangularAreaPenalty κ)
    ⦃n r s : ℕ⦄ (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (harea : n ^ 2 ≤ r * s) (hne : (r, s) ≠ (n, n)) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ)
      < κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by
  rcases le_total r s with hrs | hsr
  · exact h hn hr hs hrs harea hne
  · have hneSwapped : (s, r) ≠ (n, n) := by
      intro heq
      apply hne
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    have hswapped := h hn hs hr hsr (by simpa [Nat.mul_comm] using harea) hneSwapped
    simpa [tauRect_comm, Nat.mul_comm] using hswapped
end StrictRectangularAreaPenalty
end SquareMaximality
