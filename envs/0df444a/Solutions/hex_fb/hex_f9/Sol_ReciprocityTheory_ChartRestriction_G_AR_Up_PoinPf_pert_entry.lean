-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.pert_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:13.230199+00:00
-- url     : https://prove2.me/submissions/df9aca63-7ce6-4175-8c87-6fdf304728e7

import Definitions.hex_bc.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfG
import Definitions.hex_13.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfH
import Theorems.hex_bb.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Kc_entry
import Theorems.hex_a9.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_N_entries
import Theorems.hex_ca.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Mq_isUpq
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution (X : Data E r) {x0 x : Frame X.Ψ r} (hx0 : IsOrth X x0) (hx : IsOrth X x)
    (w : V (nd X)) (τ : X.Ψ) (i j : Fin X.p0) :
    ‖(((Mq X x0 x τ).toBlocks₂₂)⁻¹ * (Mq X x0 x τ).toBlocks₂₁ * (Nw X w τ).toBlocks₁₂ +
      (Nw X w τ).toBlocks₂₂) i j - (1 : Matrix (Fin X.p0) (Fin X.p0) ℂ) i j‖ ≤ ((r : ℝ) + 1) * ‖w‖ := by
  set K := ((Mq X x0 x τ).toBlocks₂₂)⁻¹ * (Mq X x0 x τ).toBlocks₂₁ with hKdef
  have hK : ∀ i l, ‖K i l‖ ≤ 1 := fun i l => Kc_entry (Mq_isUpq X hx0 hx τ) i l
  have hN12 : ∀ l j, ‖(Nw X w τ).toBlocks₁₂ l j‖ ≤ ‖w‖ := fun l j => by
    have := N_entries X w τ (Sum.inl l) (Sum.inr j)
    simpa [Matrix.toBlocks₁₂, Matrix.one_apply] using this
  have hN22 : ‖(Nw X w τ).toBlocks₂₂ i j - (1 : Matrix (Fin X.p0) (Fin X.p0) ℂ) i j‖ ≤ ‖w‖ := by
    have := N_entries X w τ (Sum.inr i) (Sum.inr j)
    simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using this
  rw [Matrix.add_apply, add_sub_assoc, Matrix.mul_apply]
  have hr : ((r - X.p0 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r X.p0
  calc ‖∑ l, K i l * (Nw X w τ).toBlocks₁₂ l j +
        ((Nw X w τ).toBlocks₂₂ i j - (1 : Matrix (Fin X.p0) (Fin X.p0) ℂ) i j)‖
      ≤ ‖∑ l, K i l * (Nw X w τ).toBlocks₁₂ l j‖ +
          ‖(Nw X w τ).toBlocks₂₂ i j - (1 : Matrix (Fin X.p0) (Fin X.p0) ℂ) i j‖ := norm_add_le _ _
    _ ≤ ∑ _l : Fin (r - X.p0), ‖w‖ + ‖w‖ := by
        refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)) hN22
        rw [norm_mul]
        calc ‖K i l‖ * ‖(Nw X w τ).toBlocks₁₂ l j‖ ≤ 1 * ‖w‖ :=
              mul_le_mul (hK i l) (hN12 l j) (norm_nonneg _) zero_le_one
          _ = ‖w‖ := one_mul _
    _ ≤ ((r : ℝ) + 1) * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [norm_nonneg w]
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
