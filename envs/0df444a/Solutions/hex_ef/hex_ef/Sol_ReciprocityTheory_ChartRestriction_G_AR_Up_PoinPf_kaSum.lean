-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.kaSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:37.107162+00:00
-- url     : https://prove2.me/submissions/7aa8da21-edec-40b1-8ff4-9c9a4ddb17ee

import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_53.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPf
import Definitions.hex_bc.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfG
import Theorems.hex_3b.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Mq_div
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_2a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_isOrth_lact
import Theorems.hex_ca.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_Mq_isUpq
import Theorems.hex_93.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_orth
import Theorems.hex_7a.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_sep
import Theorems.hex_87.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_sum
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
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (hx0 : IsOrth X x0) (hPD : PropDisc X) {s : ℝ}
    (hs : 2 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < s) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x, IsOrth X x →
      ∑' γ : X.Γ, ENNReal.ofReal (kaY X x0 s (lact γ.1 x)) ≤ C := by
  obtain ⟨c, hc, hsep⟩ := sep X hx0 hPD
  set f := Fintype.card X.Ψ with hf
  set eΨ : Fin f ≃ X.Ψ := (Fintype.equivFin X.Ψ).symm with heΨ
  have hs' : 2 * (f : ℝ) * (((r - X.p0 + X.p0 : ℕ) : ℝ)) ^ 2 < s := by
    rw [Nat.sub_add_cancel X.p0_le, hf, Fintype.card_coe]; exact hs
  obtain ⟨C, hC, hbd⟩ := sumBd_sum (p := r - X.p0) (q := X.p0) (f := f) hs' hc
  refine ⟨C, hC, fun x hx => ?_⟩
  set xx : X.Γ → Fin f → Matrix (Fin (r - X.p0) ⊕ Fin X.p0) (Fin (r - X.p0) ⊕ Fin X.p0) ℂ :=
    fun γ k => Mq X x0 (lact γ.1 x) (eΨ k) with hxx
  have hU : ∀ a k, IsUpq (xx a k) := fun a k =>
    Mq_isUpq X hx0 (PairUnfoldPf.isOrth_lact X a.2 hx) _
  have hS : ∀ a b : X.Γ, a ≠ b → ∃ k i j,
      c ≤ ‖(xx b k * (xx a k)⁻¹) i j -
        (1 : Matrix (Fin (r - X.p0) ⊕ Fin X.p0) (Fin (r - X.p0) ⊕ Fin X.p0) ℂ) i j‖ := by
    intro a b hab
    have hδ : b.1 * a.1⁻¹ ∈ X.Γ := X.Γ.mul_mem b.2 (X.Γ.inv_mem a.2)
    have hne : b.1 * a.1⁻¹ ≠ 1 := fun h => hab (Subtype.ext (mul_inv_eq_one.1 h).symm)
    obtain ⟨τ, i', j', hij⟩ := hsep _ hδ hne
    refine ⟨eΨ.symm τ, (eS X).symm i', (eS X).symm j', ?_⟩
    simp only [hxx, Equiv.apply_symm_apply]
    rw [Mq_div X hx0 hx]
    unfold Mq
    rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.map_apply]
    have h1 : (1 : Matrix (Fin (r - X.p0) ⊕ Fin X.p0) (Fin (r - X.p0) ⊕ Fin X.p0) ℂ)
        ((eS X).symm i') ((eS X).symm j') = starRingEnd ℂ ((1 : Matrix (Fin r) (Fin r) ℂ) i' j') := by
      simp [Matrix.one_apply, apply_ite]
    rw [h1, ← map_sub, Complex.norm_conj]
    exact hij
  have hsum := hbd X.Γ xx hU hS
  refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) hsum
  rw [kaY_orth X hx0 (PairUnfoldPf.isOrth_lact X γ.2 hx) s]
  congr 1
  exact (Fintype.prod_equiv eΨ _ _ (fun k => rfl)).symm
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
