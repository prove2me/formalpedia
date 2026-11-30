-- Prove2me | solution 1 for GlobalTheory.ProperImmersionPoint.levi_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:14:48.247381+00:00
-- url     : https://prove2.me/submissions/fb8a7e65-c0c4-414e-9bcd-2c83f9f598bf

import Mathlib
import Definitions.hex_87.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpolationModelInequalities
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_ae.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSelectForms
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CptDifferentiable
import Theorems.hex_25.hex_da.Thm_GlobalTheory_ProperImmersionPoint_cpt_differentiable
import Theorems.hex_d0.hex_9a.Thm_GlobalTheory_ProperImmersionPoint_sum_norm_pos
import Theorems.hex_96.hex_cf.Thm_GlobalTheory_ProperImmersionPoint_ratio_pos
import Theorems.hex_1c.hex_8a.Thm_GlobalTheory_ProperImmersionPoint_log_ratio
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
import Theorems.hex_cb.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_const_mul
import Theorems.hex_a0.hex_ac.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_re_nonpos_of_isLocalMax
import Theorems.hex_64.hex_1e.Thm_ReciprocityTheory_L2DbarEstimates_contDiffOn_of_differentiableOn
import Theorems.hex_f6.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_leviV_log_sum_nonneg
import Theorems.hex_52.hex_56.Thm_ReciprocityTheory_L2DbarEstimates_logPshAt_normSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ProperImmersionPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ProperImmersionPoint
theorem _root_.solution {r : ℕ} {X : Data E r} {L eW : Wt X.Ψ r} {N a : ℕ}
    {w : Fin N → Frame X.Ψ r → ℂ} {et : Frame X.Ψ r → ℂ} (ha : 0 < a)
    (hw : ∀ k, X.IsSec L (w k)) (hnz : ∀ x ∈ X.dom, ∃ k, w k x ≠ 0) (het : X.IsSec eW et)
    (hpos : ∀ x0 ∈ X.dom, ∀ z, cpt X x0 z ∈ X.dom → ∀ ξ : Fin (nd X) → ℂ, ξ ≠ 0 →
      0 < leviM X (phla X (a • L - eW)) x0 z ξ)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (he : et x ≠ 0) (hmax : ∀ y ∈ X.dom, ratio X L eW a w et y ≤ ratio X L eW a w et x) (ξ : Fin (nd X) → ℂ)
    (hξ : ξ ≠ 0) :
    0 < (leviV (nd X) (fun z => ((Real.log (∑ k, ‖w k (cpt X x z)‖ ^ 2) : ℝ) : ℂ)) 0 ξ).re := by
  have hz : cpt X x 0 = x := IW.cpt_zero X x
  have h0 : (0 : V (nd X)) ∈ OmF X x := by
    change cpt X x 0 ∈ X.dom
    rwa [hz]
  have hO := ExF.isOpen_OmF X x
  have htn : OmF X x ∈ 𝓝 (0 : V (nd X)) := hO.mem_nhds h0
  have holo : ∀ {P : Frame X.Ψ r → ℂ}, DifferentiableOn ℂ P X.dom →
      ContDiffAt ℂ 2 (fun z => P (cpt X x z)) 0 := by
    intro P hP
    have h1 : DifferentiableOn ℂ (fun z => P (cpt X x z)) (OmF X x) :=
      hP.comp (cpt_differentiable X x).differentiableOn fun _ hz => hz
    exact ((contDiffOn_of_differentiableOn _ _ _ hO h1).contDiffAt htn).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hga := holo het.1
  have hgw : ∀ k, ContDiffAt ℂ 2 (fun z => w k (cpt X x z)) 0 := fun k =>
    holo (hw k).1
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a : ℝ) := ⟨_, rfl⟩
  have hm' : (1 : ℝ) ≤ m := by
    rw [hm]
    exact_mod_cast ha
  obtain ⟨fα, hfα⟩ : ∃ f : V (nd X) → ℝ,
      f = fun v => Real.log (Complex.normSq (et (cpt X x v))) := ⟨_, rfl⟩
  obtain ⟨fP, hfP⟩ : ∃ f : V (nd X) → ℝ, f = fun v => phla X (a • L - eW) (cpt X x v) := ⟨_, rfl⟩
  obtain ⟨fW, hfW⟩ : ∃ f : V (nd X) → ℝ,
      f = fun v => Real.log (∑ k, ‖w k (cpt X x v)‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ f : V (nd X) → ℝ,
      f = fun v => (fα v + fP v) + (-m) * fW v := ⟨_, rfl⟩
  have hαc : ContDiffAt ℝ 2 (fun v => Complex.normSq (et (cpt X x v))) 0 := by
    have := (contDiff_norm_sq ℝ).comp_contDiffAt (0 : V (nd X)) (hga.restrict_scalars ℝ)
    simpa [Function.comp_def, Complex.normSq_eq_norm_sq] using this
  have hα0 : Complex.normSq (et (cpt X x 0)) ≠ 0 := by
    rw [hz]; exact (Complex.normSq_pos.2 he).ne'
  have hcα : ContDiffAt ℝ 2 fα 0 := by rw [hfα]; exact hαc.log hα0
  have hcP : ContDiffAt ℝ 2 fP 0 := by
    rw [hfP]; exact (IW.phla_cpt_cdAt X x h0 _).of_le (WithTop.coe_le_coe.2 le_top)
  have hWc : ContDiffAt ℝ 2 (fun v => ∑ k, ‖w k (cpt X x v)‖ ^ 2) 0 :=
    ContDiffAt.sum (fun k _ => (contDiff_norm_sq ℝ).comp_contDiffAt _ ((hgw k).restrict_scalars ℝ))
  have hW0 : (∑ k, ‖w k (cpt X x 0)‖ ^ 2) ≠ 0 := (sum_norm_pos hnz h0).ne'
  have hcW : ContDiffAt ℝ 2 fW 0 := by rw [hfW]; exact hWc.log hW0
  have hc1 : ContDiffAt ℝ 2 (fun v => fα v + fP v) 0 := hcα.add hcP
  have hc2 : ContDiffAt ℝ 2 (fun v => (-m) * fW v) 0 := contDiffAt_const.mul hcW
  have hch : ContDiffAt ℝ 2 h 0 := by rw [hh]; exact hc1.add hc2
  have hne : ∀ᶠ v in 𝓝 (0 : V (nd X)), et (cpt X x v) ≠ 0 :=
    hga.continuousAt.eventually_ne (by rw [hz]; exact he)
  have hloc : ∀ᶠ v in 𝓝 (0 : V (nd X)), h v = Real.log (ratio X L eW a w et (cpt X x v)) := by
    filter_upwards [htn, hne] with v hv hv'
    rw [log_ratio hnz hv hv', hh, hfα, hfP, hfW, hm]
  have hmaxh : IsLocalMax h 0 := by
    have h00 := hloc.self_of_nhds
    rw [hz] at h00
    filter_upwards [hloc, htn, hne] with v hv hvt hv'
    rw [hv, h00]
    exact Real.log_le_log (ratio_pos hnz hvt hv') (hmax _ hvt)
  have hL := Y.LocalMaximumSecondDerivative.leviV_re_nonpos_of_isLocalMax hch hmaxh ξ
  have e1 : leviV (nd X) (fun y => ((h y : ℝ) : ℂ)) 0 ξ =
      leviV (nd X) (fun y => ((fα y + fP y : ℝ) : ℂ)) 0 ξ +
        leviV (nd X) (fun y => (((-m) * fW y : ℝ) : ℂ)) 0 ξ := by
    rw [hh]; exact Y.LocalMaximumSecondDerivative.leviV_ofReal_add hc1 hc2 ξ
  have e2 : leviV (nd X) (fun y => ((fα y + fP y : ℝ) : ℂ)) 0 ξ =
      leviV (nd X) (fun y => ((fα y : ℝ) : ℂ)) 0 ξ +
        leviV (nd X) (fun y => ((fP y : ℝ) : ℂ)) 0 ξ :=
    Y.LocalMaximumSecondDerivative.leviV_ofReal_add hcα hcP ξ
  rw [e1, e2, Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul _ hcW] at hL
  simp only [Complex.add_re, Complex.re_ofReal_mul] at hL
  have hαnn : 0 ≤ (leviV (nd X) (fun y => ((fα y : ℝ) : ℂ)) 0 ξ).re := by
    have hpos' : 0 < ∑ _j : Fin 1, Complex.normSq (et (cpt X x 0)) := by
      simp only [Fin.sum_univ_one, hz]; exact Complex.normSq_pos.2 he
    have := leviV_log_sum_nonneg (m := 1)
      (u := fun _ v => Complex.normSq (et (cpt X x v))) (x := 0)
      (fun _ => hαc) (fun _ => logPshAt_normSq hga) hpos' ξ
    rw [hfα]; simpa using this
  have hPpos : 0 < (leviV (nd X) (fun y => ((fP y : ℝ) : ℂ)) 0 ξ).re := by
    rw [hfP]; exact hpos x hx 0 h0 ξ hξ
  have hfin : 0 < (leviV (nd X) (fun y => ((fW y : ℝ) : ℂ)) 0 ξ).re := by
    by_contra hle
    push Not at hle
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ m) (neg_nonneg.2 hle)
    nlinarith
  rw [hfW] at hfin
  exact hfin
end GlobalTheory.ProperImmersionPoint
