-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_local_bound_0e8682898de2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:30.479149+00:00
-- url     : https://prove2.me/submissions/874bef3e-fb6f-4764-bbfb-8b04dfd79c3d

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_1c.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionImageSup
import Theorems.hex_3b.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_analyticOnNhd_eval_9b56cf2eb43e
import Theorems.hex_95.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_sq_div_pow_eq_5b68c7b8513c
import Theorems.hex_3a.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_lintegral_chart_le_86f4b22aeef4
import Theorems.hex_3c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_lift_blockNonzero_cc647d61fd41
import Theorems.hex_d3.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_ratio_blockPt_eq_7867140b741f
import Theorems.hex_73.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_continuous_ratio_baef0ffa15d3
import Theorems.hex_43.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_isOpen_iff_3d007405dc62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
theorem _root_.solution (hC : ChartSupBound.Statement) (d : HSMBlockDatum D K ι Ω) (x₀ : d.R.X) :
    ∃ N : Set d.R.X, IsOpen N ∧ x₀ ∈ N ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ f : MRingOver ℂ ι, IsMultiHomog f (blockDeg d.k₀ n) → ∀ y ∈ N,
        (‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n) ^ 2 ≤
          C * (n : ℝ) ^ D * blockL2NormComplex d n f ^ 2 := by
  have : IsProbabilityMeasure d.dV := d.vol.1
  obtain ⟨j, hj⟩ := d.R.A.cover x₀
  set e := d.R.A.chart j with he
  obtain ⟨ν, hνs, hνpos, hνV⟩ := d.vol.2 j
  have hVo : IsOpen (e.target ∩ e.symm ⁻¹' d.R.U x₀) := e.isOpen_inter_preimage_symm (d.R.isOpen_U x₀)
  have hx₀V : e x₀ ∈ e.target ∩ e.symm ⁻¹' d.R.U x₀ :=
    ⟨e.map_source hj, by rw [mem_preimage, e.left_inv hj]; exact d.R.mem_U x₀⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo _ hx₀V
  have hKV : Metric.closedBall (e x₀) (δ / 2) ⊆ e.target ∩ e.symm ⁻¹' d.R.U x₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδV
  have hLa : ∀ p, AnalyticOnNhd ℂ (fun w => d.R.lift x₀ (e.symm w) p) (e.target ∩ e.symm ⁻¹' d.R.U x₀) :=
    fun p => d.R.holo x₀ p j
  have hLne : ∀ w ∈ e.target ∩ e.symm ⁻¹' d.R.U x₀, ∀ k, ∃ i, d.R.lift x₀ (e.symm w) ⟨k, i⟩ ≠ 0 :=
    fun w hw => lift_blockNonzero d hw.2
  have hψ : ContDiffOn ℝ 2 (fun w => 2 * Real.log (d.A.h (d.R.lift x₀ (e.symm w))))
      (e.target ∩ e.symm ⁻¹' d.R.U x₀) := by
    have hL2 : ContDiffOn ℝ 2 (fun w => d.R.lift x₀ (e.symm w)) (e.target ∩ e.symm ⁻¹' d.R.U x₀) :=
      contDiffOn_pi.2 fun p => ((hLa p).contDiffOn_of_completeSpace).restrict_scalars ℝ
    have hh : ContDiffOn ℝ 2 (fun w => d.A.h (d.R.lift x₀ (e.symm w))) (e.target ∩ e.symm ⁻¹' d.R.U x₀) :=
      (d.semipos.1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).comp hL2 fun w hw => hLne w hw
    exact contDiffOn_const.mul (hh.log fun w hw => (d.A.pos _ (hLne w hw)).ne')
  obtain ⟨C₀, hC₀⟩ := hC D (e.target ∩ e.symm ⁻¹' d.R.U x₀) (Metric.closedBall (e x₀) (δ / 2)) _ ν hVo
    (isCompact_closedBall _ _) hKV hψ (hνs.continuousOn.mono inter_subset_left) fun z hz => hνpos z hz.1
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x₀) (δ / 2), e.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hj, Metric.mem_ball_self (half_pos hδ)⟩, max C₀ 0, le_max_right _ _, fun n hn f hf y hy => ?_⟩
  have hgc := (continuous_ratio d hf).pow 2
  have hgm : Measurable fun y => ENNReal.ofReal ((‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n) ^ 2) :=
    ENNReal.measurable_ofReal.comp hgc.measurable
  have hgi : Integrable (fun y => (‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n) ^ 2) d.dV :=
    hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI0 : 0 ≤ ∫ y, (‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n) ^ 2 ∂d.dV :=
    integral_nonneg fun y => sq_nonneg _
  have hres : blockL2NormComplex d n f ^ 2 = ∫ y, (‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n) ^ 2 ∂d.dV := by
    rw [blockL2NormComplex, Real.sq_sqrt hI0]
  have hid : ∀ w ∈ e.target ∩ e.symm ⁻¹' d.R.U x₀,
      ‖eval (d.R.lift x₀ (e.symm w)) f‖ ^ 2 *
          Real.exp (-(n : ℝ) * (2 * Real.log (d.A.h (d.R.lift x₀ (e.symm w))))) =
        (‖eval (blockPt d (e.symm w)) f‖ / d.A.h (blockPt d (e.symm w)) ^ n) ^ 2 := by
    intro w hw
    rw [ratio_blockPt_eq d hf hw.2]
    exact (sq_div_pow_eq (d.A.pos _ (hLne w hw)) n).symm
  have key := hC₀ n hn _ (analyticOnNhd_eval hLa f) (e y) (Metric.ball_subset_closedBall hy.2)
  have hyV : e y ∈ e.target ∩ e.symm ⁻¹' d.R.U x₀ := hKV (Metric.ball_subset_closedBall hy.2)
  rw [hid _ hyV, e.left_inv hy.1] at key
  have hint : ∫⁻ z in e.target ∩ e.symm ⁻¹' d.R.U x₀,
      ENNReal.ofReal (‖eval (d.R.lift x₀ (e.symm z)) f‖ ^ 2 *
        Real.exp (-(n : ℝ) * (2 * Real.log (d.A.h (d.R.lift x₀ (e.symm z))))) * ν z) ≤
      ENNReal.ofReal (blockL2NormComplex d n f ^ 2) := by
    rw [hres, ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun y => sq_nonneg _)]
    calc _ = ∫⁻ z in e.target ∩ e.symm ⁻¹' d.R.U x₀, ENNReal.ofReal (ν z) *
            ENNReal.ofReal ((‖eval (blockPt d (e.symm z)) f‖ / d.A.h (blockPt d (e.symm z)) ^ n) ^ 2) := by
          refine setLIntegral_congr_fun hVo.measurableSet fun z hz => ?_
          rw [hid z hz, mul_comm, ENNReal.ofReal_mul (hνpos z hz.1).le]
      _ ≤ ∫⁻ z in e.target, ENNReal.ofReal (ν z) *
            ENNReal.ofReal ((‖eval (blockPt d (e.symm z)) f‖ / d.A.h (blockPt d (e.symm z)) ^ n) ^ 2) :=
          lintegral_mono_set inter_subset_left
      _ ≤ _ := lintegral_chart_le e d.dV hνs.continuousOn hνV hgm
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ D := by positivity
  have h2 : ENNReal.ofReal ((‖eval (blockPt d y) f‖ / d.A.h (blockPt d y) ^ n) ^ 2) ≤
      ENNReal.ofReal (max C₀ 0 * (n : ℝ) ^ D * blockL2NormComplex d n f ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0)) hint)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup
