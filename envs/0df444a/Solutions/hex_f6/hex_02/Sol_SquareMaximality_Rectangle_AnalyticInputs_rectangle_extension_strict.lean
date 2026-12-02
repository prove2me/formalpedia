-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.rectangle_extension_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:59.68625+00:00
-- url     : https://prove2.me/submissions/56e4c1b5-362d-4b20-a931-95c56bddc8ac

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_76.hex_54.Thm_SquareMaximality_Rectangle_AnalyticInputs_alpha_pos
import Theorems.hex_d8.hex_db.Thm_SquareMaximality_Rectangle_AnalyticInputs_residualSum_lt_alpha
import Theorems.hex_0e.hex_78.Thm_SquareMaximality_Rectangle_AnalyticInputs_log_telescope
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
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution (h : AnalyticInputs κ) {r s : ℕ}
    (hr : 0 < r) (hrs : r < s) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect r r : ℝ) <
      κ * (r : ℝ) * ((s - r : ℕ) : ℝ) := by
  have htel := h.log_telescope hr hr (Nat.le_of_lt hrs)
  have hres := h.residualSum_lt_alpha hr (le_refl r) hrs
  have heps := h.epsilon_nonneg hr
  have hgap : (1 : ℝ) ≤ ((s - r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.sub_pos_of_lt hrs))
  have hmargin : h.alpha ≤ ((s - r : ℕ) : ℝ) * h.alpha := by
    simpa using mul_le_mul_of_nonneg_right hgap (le_of_lt h.alpha_pos)
  rw [htel, h.cError hr]
  ring_nf at hmargin ⊢
  nlinarith
end SquareMaximality.Rectangle.AnalyticInputs
