-- Prove2me | solution 2 for GlobalTheory.PoleDbar.poleSolve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:55:37.606485+00:00
-- url     : https://prove2.me/submissions/f5592fb1-8b05-4c3b-9589-415d3114f1de

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_a8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsPhlaBound
import Theorems.hex_b2.hex_99.Thm_GlobalTheory_PoleDbar_exists_cutoff
import Theorems.hex_73.hex_a0.Thm_GlobalTheory_PoleDbar_exists_phla_bound
import Theorems.hex_23.hex_f6.Thm_GlobalTheory_PoleDbar_measurable_rhF
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_PoleDbar_levi_eF_nonneg
import Theorems.hex_ac.hex_1d.Thm_GlobalTheory_PoleDbar_lintegral_muF
import Theorems.hex_aa.hex_07.Thm_GlobalTheory_SublevelFin_muF_sublevel_lt_top
import Theorems.hex_b5.hex_14.Thm_GlobalTheory_Up_BlockConst_add
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_de.hex_57.Thm_GlobalTheory_Up_FreeBall_of_le
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_Up_rhX_cpt
import Theorems.hex_86.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_eF_contDiffAt
import Theorems.hex_7c.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isCompact_subF
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_0d.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_contDiffAt
import Theorems.hex_cd.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_hormander_open
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_ee.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_logDens_contDiffAt
import Theorems.hex_bf.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_rhF_contDiffAt
import Theorems.hex_80.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RhGradFStatement_holds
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
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
import Theorems.hex_cb.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_const_mul
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_12.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_exists_cutoff
import Theorems.hex_9a.hex_d7.Thm_ReciprocityTheory_L2DbarEstimates_wdb_ofReal
import Theorems.hex_de.hex_35.Thm_ReciprocityTheory_L2DbarEstimates_wdb_ofReal_comp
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PoleDbar
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PoleDbar
theorem _root_.solution : MeasInvStatement (E := E) → GlobalTheory.Up.PoleSolve (E := E) := by
  intro hI r X G x0 la κ ε C bb m h0 hla hε hbb hm hL
  obtain ⟨χ, D, hχ, h1, h2, h3, hD, hd⟩ := exists_cutoff hε
  obtain ⟨A, hA⟩ := exists_phla_bound X h0 hla ε
  have hU := OntoB.isOpen_OmF X x0
  have hD0 : 0 ≤ D := (sq_nonneg _).trans (hD 0)
  set R : ℝ := ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) with hR
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hc : 0 < m - κ - bb := by linarith
  set K : ℝ := D * R / (m - κ - bb) with hK
  have hK0 : 0 ≤ K := by positivity
  set S : Set (V (nd X)) := rhF X x0 ⁻¹' Set.Icc (ε / 2) ε with hS
  have hSm : MeasurableSet S := measurable_rhF X x0 measurableSet_Icc
  have hfin : muF X x0 S < ⊤ :=
    (measure_mono fun z hz => hz.2).trans_lt (SublevelFin.muF_sublevel_lt_top hI r X x0 h0 ε)
  refine ⟨χ, ENNReal.ofReal (K * Real.exp (A + C + bb * ε)) * muF X x0 S, hχ.continuous, h1, h2, h3,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, fun δ ψ hψ => ?_⟩
  obtain ⟨hψs, hψl⟩ := hψ.2.2.1 x0 h0
  set φ : V (nd X) → ℝ := fun z => (phla X la (cpt X x0 z) + ψ (cpt X x0 z)) +
    ((-1) * Real.log (densF X x0 z) + (-bb) * rhF X x0 z) with hφ
  have s1 : ∀ z ∈ OmF X x0, ContDiffAt ℝ ∞ (fun w => phla X la (cpt X x0 w)) z :=
    fun z hz => IW.phla_cpt_cdAt X x0 hz la
  have s2 : ∀ z ∈ OmF X x0, ContDiffAt ℝ ∞ (fun w => ψ (cpt X x0 w)) z :=
    fun z hz => hψs.contDiffAt (hU.mem_nhds hz)
  have s3 : ∀ z ∈ OmF X x0, ContDiffAt ℝ ∞ (fun w => Real.log (densF X x0 w)) z :=
    fun z hz => OntoB.logDens_contDiffAt hz
  have s4 : ∀ z ∈ OmF X x0, ContDiffAt ℝ ∞ (rhF X x0) z := fun z hz => OntoB.rhF_contDiffAt hz
  have hφl : ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ, (m - κ - bb) * leviRh X x0 z ξ ≤
      (leviV (nd X) (fun w => ((φ w : ℝ) : ℂ)) z ξ).re := by
    intro z hz ξ
    have t1 := (s1 z hz).of_le HE.two_le_inf
    have t2 := (s2 z hz).of_le HE.two_le_inf
    have t3 := (s3 z hz).of_le HE.two_le_inf
    have t4 := (s4 z hz).of_le HE.two_le_inf
    have a1 := hL z hz ξ
    have a2 := hψl z hz ξ
    simp only [hφ]
    rw [Y.LocalMaximumSecondDerivative.leviV_ofReal_add (t1.add t2) ((contDiffAt_const.mul t3).add (contDiffAt_const.mul t4)),
      Y.LocalMaximumSecondDerivative.leviV_ofReal_add t1 t2,
      Y.LocalMaximumSecondDerivative.leviV_ofReal_add (contDiffAt_const.mul t3) (contDiffAt_const.mul t4),
      Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul _ t3, Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul _ t4]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    unfold leviO leviM leviDens at *
    unfold leviRh at *
    linarith
  have hexp : ∀ z ∈ OmF X x0, Real.exp (-φ z) = densF X x0 z *
      (Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z) := by
    intro z hz
    unfold kaF
    rw [← Real.exp_sub]
    conv_rhs => rw [← Real.exp_log (OntoB.densF_pos hz), ← Real.exp_add]
    congr 1
    simp only [hφ]
    ring
  obtain ⟨F, hF, hest⟩ := HE.hormander_open hU (eF X x0)
    (fun z hz => (ExF.eF_contDiffAt X x0 h0 hz).contDiffWithinAt) (levi_eF_nonneg X h0)
    (ExF.isCompact_subF X x0 h0) φ
    (fun z hz => (((s1 z hz).add (s2 z hz)).add ((contDiffAt_const.mul (s3 z hz)).add
      (contDiffAt_const.mul (s4 z hz)))).contDiffWithinAt)
    (fun z hz ξ => (mul_nonneg hc.le (Up.leviRh_nonneg h0 hz ξ)).trans (hφl z hz ξ))
    (fun z => ((χ (rhF X x0 z) : ℝ) : ℂ))
    (fun z hz => (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (hχ.contDiffAt.comp z (s4 z hz))).contDiffWithinAt)
    (S.indicator fun _ => ENNReal.ofReal K) (measurable_const.indicator hSm) (fun z hz ξ => by
      have hrd : DifferentiableAt ℝ (rhF X x0) z := (s4 z hz).differentiableAt (by simp)
      have hcd : DifferentiableAt ℝ χ (rhF X x0 z) := hχ.differentiable (by simp) _
      have e : ‖∑ j, wdb (nd X) j (fun z => ((χ (rhF X x0 z) : ℝ) : ℂ)) z * (starRingEnd ℂ) (ξ j)‖ ^ 2 =
          deriv χ (rhF X x0 z) ^ 2 * Complex.normSq
            (∑ j, wd (nd X) j (fun w => ((rhF X x0 w : ℝ) : ℂ)) z * ξ j) := by
        simp only [wdb_ofReal_comp hcd hrd, wdb_ofReal hrd, mul_assoc, ← map_mul]
        rw [← Finset.mul_sum, ← map_sum, norm_mul, Complex.norm_conj, mul_pow,
          Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e]
      by_cases hzS : z ∈ S
      · rw [Set.indicator_of_mem hzS, ← ENNReal.ofReal_mul hK0]
        refine ENNReal.ofReal_le_ofReal ?_
        have g1 : _ ≤ R * leviRh X x0 z ξ := RhGradFStatement_holds r X x0 h0 z hz ξ
        refine (mul_le_mul (hD _) g1 (Complex.normSq_nonneg _) hD0).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hφl z hz ξ) hK0)
        rw [hK]
        field_simp
      · rw [hd _ hzS]
        simp)
  refine ⟨F, hF, ?_⟩
  rw [lintegral_muF]
  refine le_trans (le_of_eq ?_) (hest.trans ?_)
  · refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
    rw [hexp z hz, ← ENNReal.ofReal_mul (OntoB.densF_pos hz).le]
    congr 1
    ring
  · rw [← lintegral_indicator_const hSm, lintegral_muF]
    refine setLIntegral_mono' hU.measurableSet fun z hz => ?_
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS, hexp z hz, ← ENNReal.ofReal_mul hK0,
        ← ENNReal.ofReal_mul (OntoB.densF_pos hz).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (OntoB.densF_pos hz).le
      unfold kaF
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.2 ?_
      have b1 := hA z hz hzS.2
      have b2 := hψ.2.2.2.2 _ hz (by rw [Up.rhX_cpt h0 hz]; exact hzS.1)
        (by rw [Up.rhX_cpt h0 hz]; exact hzS.2)
      have b3 := mul_le_mul_of_nonneg_left hzS.2 hbb
      linarith
    · rw [Set.indicator_of_notMem hzS, zero_mul]
      exact zero_le
end GlobalTheory.PoleDbar
