-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.KU.kaUnfold_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:47.325156+00:00
-- url     : https://prove2.me/submissions/c0b0ea31-a66e-4583-8eaf-b53f27250ed9

import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_d8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPf
import Theorems.hex_24.hex_b5.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_countable___ab97de32dd45
import Theorems.hex_97.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_meas_Hg
import Theorems.hex_65.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Hg_rmul
import Theorems.hex_0d.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_Hg_lact_cpt
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_ae_OmF
import Theorems.hex_62.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_cpt
import Theorems.hex_d3.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_lact
import Theorems.hex_55.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_lact
import Theorems.hex_20.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_isOrth_lact
import Theorems.hex_5a.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_kaF_eq
import Theorems.hex_18.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_meas_kap
import Theorems.hex_37.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_muF_lact
import Theorems.hex_87.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_sum_bound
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.KU
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Matrix
open scoped ENNReal ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.KU
theorem _root_.solution (hMI : MeasInvStatement (E := E)) (hSB : SumBoundStatement) :
    KaUnfoldStatement (E := E) := by
  intro r X x0 ho hPD FF hFF bb hbb
  obtain ⟨C, hC, hCb⟩ := sum_bound hSB X ho hPD bb hbb
  have := countable_Γ X
  refine ⟨C, hC, fun φ hφ hφB hφΓ => ?_⟩
  have hae : ∀ᵐ z ∂muF X x0, z ∈ OmF X x0 := ExtFPf.ae_OmF (X := X) (x0 := x0)
  have hT := (cont_cpt X x0).measurable
  have hI : ∀ γ : X.Γ, Measurable fun z => FF.indicator
      (fun z => ENNReal.ofReal (kap X x0 bb (lact γ.1 (cpt X x0 z))) * φ (cpt X x0 z)) z := fun γ =>
    ((meas_kap X x0 bb).comp ((cont_lact X γ.1).comp (cont_cpt X x0)).measurable).ennreal_ofReal.mul
      (hφ.comp hT) |>.indicator hFF.1
  have step1 : ∫⁻ z, ENNReal.ofReal (kaF X x0 bb z) * φ (cpt X x0 z) ∂muF X x0 ≤
      ∫⁻ z, ∑' γ : X.Γ, Hg X x0 FF bb φ γ.1 (cpt X x0 z) ∂muF X x0 := by
    refine lintegral_mono_ae ((hae.and (cover X hFF)).mono fun z ⟨hz, γ, hγ, hS⟩ => ?_)
    rw [kaF_eq X ho bb hz]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (⟨γ, hγ⟩ : X.Γ))
    rw [Hg, Set.indicator_of_mem (show cpt X x0 z ∈ lact γ⁻¹ ⁻¹' Sset X x0 FF from hS)]
  have step2 : ∫⁻ z, ∑' γ : X.Γ, Hg X x0 FF bb φ γ.1 (cpt X x0 z) ∂muF X x0 =
      ∑' γ : X.Γ, ∫⁻ z, Hg X x0 FF bb φ γ.1 (cpt X x0 z) ∂muF X x0 :=
    lintegral_tsum fun γ => ((meas_Hg X ho hFF.1 bb hφ γ.1).comp hT).aemeasurable
  have step3 : ∀ γ : X.Γ, ∫⁻ z, Hg X x0 FF bb φ γ.1 (cpt X x0 z) ∂muF X x0 =
      ∫⁻ z, FF.indicator (fun z => ENNReal.ofReal (kap X x0 bb (lact γ.1 (cpt X x0 z))) *
        φ (cpt X x0 z)) z ∂muF X x0 := by
    intro γ
    rw [hMI r X x0 (lact γ.1 x0) ho (isOrth_lact X γ.2 ho) (Hg X x0 FF bb φ γ.1)
      (meas_Hg X ho hFF.1 bb hφ γ.1) (fun x hx b hb => Hg_rmul X x0 FF bb hφB γ.1 hx hb),
      muF_lact X γ.2]
    refine lintegral_congr_ae (hae.mono fun z hz => ?_)
    show Hg X x0 FF bb φ γ.1 (cpt X (lact γ.1 x0) z) = _
    rw [cpt_lact, Hg_lact_cpt X ho FF bb hφΓ γ.2 hz]
  have step4 : ∑' γ : X.Γ, ∫⁻ z, FF.indicator (fun z => ENNReal.ofReal (kap X x0 bb (lact γ.1 (cpt X x0 z))) *
        φ (cpt X x0 z)) z ∂muF X x0 ≤ ∫⁻ z in FF, C * φ (cpt X x0 z) ∂muF X x0 := by
    rw [← lintegral_tsum fun γ => (hI γ).aemeasurable, ← lintegral_indicator hFF.1]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ FF
    · simp only [Set.indicator_of_mem hz]
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left (hCb z (hFF.2.1 hz)) _
    · simp [Set.indicator_of_notMem hz]
  calc ∫⁻ z, ENNReal.ofReal (kaF X x0 bb z) * φ (cpt X x0 z) ∂muF X x0
      ≤ ∑' γ : X.Γ, ∫⁻ z, Hg X x0 FF bb φ γ.1 (cpt X x0 z) ∂muF X x0 := step1.trans_eq step2
    _ = ∑' γ : X.Γ, ∫⁻ z, FF.indicator (fun z => ENNReal.ofReal (kap X x0 bb (lact γ.1 (cpt X x0 z))) *
        φ (cpt X x0 z)) z ∂muF X x0 := tsum_congr step3
    _ ≤ ∫⁻ z in FF, C * φ (cpt X x0 z) ∂muF X x0 := step4
    _ = C * ∫⁻ z in FF, φ (cpt X x0 z) ∂muF X x0 := lintegral_const_mul C (hφ.comp hT)
end ReciprocityTheory.ChartRestriction.G.AR.Up.KU
