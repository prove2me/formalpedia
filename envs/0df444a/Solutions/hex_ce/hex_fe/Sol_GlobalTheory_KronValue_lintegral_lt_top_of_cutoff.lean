-- Prove2me | solution 1 for GlobalTheory.KronValue.lintegral_lt_top_of_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:04:49.370133+00:00
-- url     : https://prove2.me/submissions/def9e5aa-da0c-4aa6-8dfb-6ee42de1f935

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_17.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralLtTopOfCutoff
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.KronValue
namespace GlobalTheory.KronValue
theorem _root_.solution {n : ℕ} {Ω : Set (V n)} (hΩ : IsOpen Ω) {d w S : V n → ℝ}
    {χ F : V n → ℂ} (hd : ContinuousOn d Ω)
    (hw : ContinuousOn w Ω) (hwpos : ∀ z ∈ Ω, 0 < w z) {δ : ℝ}
    (hB : Metric.closedBall (0 : V n) δ ⊆ Ω) (hχ : Continuous χ) (hχ0 : ∀ z, δ ≤ ‖z‖ → χ z = 0)
    {M : ℝ} (hM : ∀ z ∈ Ω, S z ≤ M) (hS : ∀ᵐ z ∂(volume.restrict Ω), 0 < S z) {p : ℝ} (hp : 0 ≤ p)
    (hfin : ∫⁻ z, ENNReal.ofReal (‖χ z - F z‖ ^ 2 * w z * S z ^ (-p))
      ∂((volume.restrict Ω).withDensity fun z => ENNReal.ofReal (d z)) < ⊤) :
    ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 * w z)
      ∂((volume.restrict Ω).withDensity fun z => ENNReal.ofReal (d z)) < ⊤ := by
  set μ := (volume.restrict Ω).withDensity fun z => ENNReal.ofReal (d z) with hμ
  have hK := isCompact_closedBall (0 : V n) δ
  have hKm : MeasurableSet (Metric.closedBall (0 : V n) δ) := hK.measurableSet
  have hμK : μ (Metric.closedBall 0 δ) < ⊤ := by
    rw [hμ, withDensity_apply _ hKm, Measure.restrict_restrict hKm, Set.inter_eq_left.2 hB]
    exact Integrable.lintegral_lt_top ((hd.mono hB).integrableOn_compact hK)
  obtain ⟨B, hBd⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => 2 * (‖χ z‖ ^ 2 * w z))
    (continuousOn_const.mul ((hχ.norm.pow 2).continuousOn.mul (hw.mono hB)))
  have hac : μ ≪ volume.restrict Ω := withDensity_absolutelyContinuous _ _
  have hae : ∀ᵐ z ∂μ, ENNReal.ofReal (‖F z‖ ^ 2 * w z) ≤
      (Metric.closedBall (0 : V n) δ).indicator (fun _ => ENNReal.ofReal B) z +
        ENNReal.ofReal (2 * M ^ p) * ENNReal.ofReal (‖χ z - F z‖ ^ 2 * w z * S z ^ (-p)) := by
    filter_upwards [hac.ae_le hS, hac.ae_le (ae_restrict_mem hΩ.measurableSet)] with z hz hzΩ
    have hz : 0 < S z := hz
    have hzΩ : z ∈ Ω := hzΩ
    have hMpos : 0 < M := hz.trans_le (hM z hzΩ)
    have hwz := hwpos z hzΩ
    have h1 : ENNReal.ofReal (2 * (‖χ z‖ ^ 2 * w z)) ≤
        (Metric.closedBall (0 : V n) δ).indicator (fun _ => ENNReal.ofReal B) z := by
      by_cases hzK : z ∈ Metric.closedBall (0 : V n) δ
      · rw [Set.indicator_of_mem hzK]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hBd z hzK))
      · have : δ ≤ ‖z‖ := by
          rw [mem_closedBall_zero_iff, not_le] at hzK; exact hzK.le
        simp [hχ0 z this]
    have h2 : 1 ≤ M ^ p * S z ^ (-p) := by
      rw [Real.rpow_neg hz.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hz p)]
      exact Real.rpow_le_rpow hz.le (hM z hzΩ) hp
    have h3 : ‖F z‖ ^ 2 ≤ 2 * ‖χ z‖ ^ 2 + 2 * ‖χ z - F z‖ ^ 2 := by
      have : ‖F z‖ ≤ ‖χ z‖ + ‖χ z - F z‖ := by
        simpa using norm_sub_le (χ z) (χ z - F z)
      nlinarith [norm_nonneg (F z), norm_nonneg (χ z), norm_nonneg (χ z - F z),
        sq_nonneg (‖χ z‖ - ‖χ z - F z‖)]
    have hA : 0 ≤ ‖χ z - F z‖ ^ 2 * w z := by positivity
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (add_le_add_left h1 _)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (mul_nonneg hA (Real.rpow_nonneg hz.le _)))).le
    nlinarith [mul_le_mul_of_nonneg_right h3 hwz.le, mul_le_mul_of_nonneg_right h2 hA]
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_add_left (measurable_const.indicator hKm), lintegral_indicator_const hKm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμK,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin⟩
end GlobalTheory.KronValue
