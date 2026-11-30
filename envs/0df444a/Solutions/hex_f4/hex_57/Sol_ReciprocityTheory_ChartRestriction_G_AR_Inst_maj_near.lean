-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.maj_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:12:55.971097+00:00
-- url     : https://prove2.me/submissions/7213ccd7-d597-4130-8e1e-77f50d947061

import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_88.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfC
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ae.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMajorantFlags
import Definitions.hex_80.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlagSpanBounds
import Definitions.hex_c3.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfB
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Theorems.hex_36.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ModeHalfA_maj_chart
import Theorems.hex_68.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ModeHalfA_maj_orth
import Theorems.hex_1d.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ModeHalfB_Ms_unif
import Theorems.hex_b5.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ModeHalfC_orthonormalize
import Theorems.hex_45.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_FD_CompactEntryBounds_det_ne_of_gram
import Theorems.hex_e4.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlagSpanBounds_sameFlag_rmul
import Theorems.hex_61.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_maj_flag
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
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open Topology Filter
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (hx0 : x0 ∈ X.dom) {κ : ℝ} (hκ : 1 < κ) :
    ∀ᶠ w in 𝓝 x0, w ∈ X.dom → ∀ τ v, κ⁻¹ * X.maj x0 τ v ≤ X.maj w τ v ∧ X.maj w τ v ≤ κ * X.maj x0 τ v := by
  obtain ⟨b0, hb0, hort, hmaj0⟩ := ReciprocityTheory.ChartRestriction.G.AR.Up.ModeHalfC.orthonormalize X hx0
  have hτ : ∀ τ : X.Ψ, ∀ᶠ w in 𝓝 x0, w ∈ X.dom → ∀ v,
      κ⁻¹ * X.maj x0 τ v ≤ X.maj w τ v ∧ X.maj w τ v ≤ κ * X.maj x0 τ v := by
    intro τ
    set Y := mat (rmul x0 b0) τ with hY
    have hYd : Y.det ≠ 0 := ReciprocityTheory.ChartRestriction.G.FD.CompactEntryBounds.det_ne_of_gram X (hort τ)
    have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hYd
    set Nf : Frame X.Ψ r → (Fin r → Fin r → ℂ) := fun w =>
      (Y⁻¹ * (mat w τ * mat b0 τ) : Matrix (Fin r) (Fin r) ℂ) with hNf
    have hmat : Continuous fun w : Frame X.Ψ r => (mat w τ : Matrix (Fin r) (Fin r) ℂ) := continuous_apply τ
    have hcont : Continuous Nf := continuous_const.matrix_mul (hmat.matrix_mul continuous_const)
    have hN0 : Nf x0 = ReciprocityTheory.ChartRestriction.G.AR.Up.ModeHalfB.Nid r := by
      show (Y⁻¹ * (mat x0 τ * mat b0 τ) : Matrix (Fin r) (Fin r) ℂ) = _
      rw [show mat x0 τ * mat b0 τ = Y from rfl, Matrix.nonsing_inv_mul _ hYu]
      funext a b
      simp [ReciprocityTheory.ChartRestriction.G.AR.Up.ModeHalfB.Nid, Matrix.one_apply]
    have hU := ReciprocityTheory.ChartRestriction.G.AR.Up.ModeHalfB.Ms_unif X τ hκ
    rw [← hN0] at hU
    have hev := (hcont.tendsto x0).eventually hU
    filter_upwards [hev] with w hw hwd v
    have hwb := ReciprocityTheory.ChartRestriction.G.FD.OrthogonalFrameDomain.rmul_mem_dom X hwd hb0
    have e1 : X.maj w τ v = X.maj (rmul w b0) τ v :=
      (ReciprocityTheory.ChartRestriction.G.FD.FlowMajorantFlags.maj_flag X hwd hwb (ReciprocityTheory.ChartRestriction.G.FD.FlagSpanBounds.sameFlag_rmul X w hb0) τ v).symm
    have hw' : mat (rmul w b0) τ = Y * Matrix.of (Nf w) := by
      show mat w τ * mat b0 τ = Y * (Y⁻¹ * (mat w τ * mat b0 τ))
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hYu]
    have e2 := ReciprocityTheory.ChartRestriction.G.AR.Up.ModeHalfA.maj_chart X (hort τ) (Nf w) hw' v
    have e3 : X.maj x0 τ v = ∑ a, ‖(Y⁻¹ *ᵥ v) a‖ ^ 2 := by
      rw [← hmaj0 τ v, ReciprocityTheory.ChartRestriction.G.AR.Up.ModeHalfA.maj_orth X hort τ v]
    obtain ⟨h1, h2⟩ := hw (Y⁻¹ *ᵥ v)
    rw [e1, e2, e3]
    exact ⟨h1, h2⟩
  filter_upwards [Filter.eventually_all.2 hτ] with w hw hwd τ v
  exact hw τ hwd v
end ReciprocityTheory.ChartRestriction.G.AR.Inst
