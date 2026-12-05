-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveSourceTripletSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:32:22.982127+00:00
-- url     : https://prove2.me/submissions/0289a343-1a14-4d1c-a32c-aea2f7f67ea4

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_8e.hex_7c.Thm_Kyprianou_Ch07_driftingOscillatingLevyMeasureCriterionV2
import Theorems.hex_8d.hex_24.Thm_Kyprianou_Ch07_Bridges_finiteMeanPartsIntegrableAndMean
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_dc.hex_60.Thm_Kyprianou_Ch08_StageB_source_spectrally_negative_real_levy_version
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem positiveFiniteMeanOfPositiveDrift
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (hexp : Integrable (fun w => Real.exp (X 1 w)) P)
    (hup : Kyprianou.Ch07.DriftsToPosInfinity P X) :
    Integrable (X 1) P ∧ 0 < ∫ w, X 1 w ∂P := by
  let a := Kyprianou.Ch07.positiveMeanPart P X
  let c := Kyprianou.Ch07.negativeMeanPart P X
  have ha : a < ⊤ := by
    have h := hasFiniteIntegral_iff_enorm.mp hexp.hasFiniteIntegral
    simp_rw [Real.enorm_of_nonneg (Real.exp_nonneg _)] at h
    apply lt_of_le_of_lt (lintegral_mono ?_) h
    intro w
    exact ENNReal.ofReal_le_ofReal
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (X 1 w)))
  have hnon : Kyprianou.Ch07.IsNontrivialLevyProcess P X := by
    unfold Kyprianou.Ch07.IsNontrivialLevyProcess
    by_contra! h
    have hz (n : ℕ) : ∀ᵐ w ∂P, X (n : NNReal) w = 0 := by
      rw [ae_iff]
      exact h (n : NNReal)
    have hz' : ∀ᵐ w ∂P, ∀ n : ℕ, X (n : NNReal) w = 0 :=
      ae_all_iff.mpr hz
    have hf : ∀ᵐ w ∂P, False := by
      filter_upwards [hup, hz'] with w hw hz
      rcases eventually_atTop.1 ((tendsto_atTop.1 hw) 1) with ⟨T, hT⟩
      obtain ⟨n, hn⟩ := exists_nat_ge T
      have hbad := hT n hn
      rw [hz n] at hbad
      linarith
    exact NeZero.ne P (by simpa using hf)
  have hcriterion := Kyprianou.Ch07.driftingOscillatingLevyMeasureCriterionV2
    P X b sigma2 ν hX hT
  have hca : c < a := by
    rcases lt_trichotomy c a with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hosc := hcriterion.2.2 (Or.inl ⟨heq.symm, ha⟩) hnon
      have hf : ∀ᵐ w ∂P, False := by
        filter_upwards [hup, hosc] with w hw ho
        rcases eventually_atTop.1 ((tendsto_atTop.1 hw) 1) with ⟨T, hT⟩
        obtain ⟨t, hTt, ht⟩ := ho.2 1 T
        have hbad := hT t hTt
        linarith
      exact NeZero.ne P (by simpa using hf)
    · exfalso
      have hdown := hcriterion.1 (Or.inl hgt)
      have hf : ∀ᵐ w ∂P, False := by
        filter_upwards [hup, hdown] with w hw hd
        rcases eventually_atTop.1 ((tendsto_atTop.1 hw) 1) with ⟨T, hT⟩
        rcases eventually_atTop.1 ((tendsto_atBot.1 hd) 0) with ⟨S, hS⟩
        have h1 := hT (max T S) (le_max_left _ _)
        have h0 := hS (max T S) (le_max_right _ _)
        linarith
      exact NeZero.ne P (by simpa using hf)
  have hc : c < ⊤ := hca.trans ha
  have hm := Kyprianou.Ch07.Bridges.finiteMeanPartsIntegrableAndMean P X (hX.1 1) ha hc
  refine ⟨?_, ?_⟩
  · exact (integrable_norm_iff ((hX.1 1).aestronglyMeasurable)).mp
      (by simpa [Real.norm_eq_abs] using hm.1)
  · rw [hm.2]
    exact sub_pos.mpr ((ENNReal.toReal_lt_toReal hc.ne ha.ne).2 hca)


private theorem log_slope_of_nonzero_limit (M : ℝ → ℝ) (m : ℝ) (hm : 0 < m)
    (hM : Tendsto (fun b : ℝ => (M b - 1) / b) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun b : ℝ => Real.log (M b) / b) (𝓝[>] 0) (𝓝 m) := by
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have hnum : Tendsto (fun b : ℝ => M b - 1) (𝓝[>] 0) (𝓝 0) := by
    have hB : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hh := hM.mul hB
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with b hb
    field_simp [ne_of_gt hb]
  have hMto : Tendsto M (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, sub_add_cancel] using hnum.add_const (1 : ℝ)
  have hMgt : ∀ᶠ b : ℝ in 𝓝[>] 0, 1 < M b := by
    filter_upwards [hpos, hM.eventually (Ioi_mem_nhds hm)] with b hb h
    apply sub_pos.mp
    have hh := (lt_div_iff₀ (show 0 < b from hb)).1 (show 0 < (M b - 1) / b from h)
    simpa only [zero_mul] using hh
  have hMpunct : Tendsto M (𝓝[>] 0) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hMto, hMgt.mono (fun b h => ne_of_gt h)⟩
  have hlog : Tendsto (fun y : ℝ => Real.log y / (y - 1)) (𝓝[≠] 1) (𝓝 1) := by
    have h := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope
    simpa [slope_fun_def_field] using h
  have hprod := (hlog.comp hMpunct).mul hM
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [hMgt] with b hb
  dsimp only [Function.comp_apply]
  have hb' : M b - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hb)
  rw [div_mul_div_comm, mul_comm (M b - 1), mul_div_mul_right _ _ hb']

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (hup : DriftsToPositiveInfinity P D.X) :
    ∃ m : ℝ, 0 < m ∧
      Tendsto (fun b : ℝ =>
        tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure b / b)
          (𝓝[>] 0) (𝓝 m) := by
  let ψ : ℝ → ℝ := tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure
  have hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ := by
    intro β t hβ ht
    obtain ⟨hi, he⟩ := source_result81_law_positive_mgf Ω P D t β hβ
    refine ⟨hi, ?_⟩
    change ψ β = Real.log (∫ ω, Real.exp (β * D.X t ω) ∂P) / (t : ℝ)
    rw [he, Real.log_exp]
    change ψ β = (t : ℝ) * ψ β / (t : ℝ)
    rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (ne_of_gt ht))]
  obtain ⟨Y, hEq, hY, hT⟩ := source_spectrally_negative_real_levy_version P D ψ hψ
  have hupY : Kyprianou.Ch07.DriftsToPosInfinity P Y := by
    filter_upwards [hEq, hup] with w hwEq hw
    have hpath : (fun t => Y t w) = (fun t => D.X t w) := funext hwEq
    rw [hpath]
    exact hw
  have hExpX : Integrable (fun w => Real.exp (D.X 1 w)) P := by
    simpa using (source_result81_law_positive_mgf Ω P D 1 1 (by norm_num)).1
  have hExpY : Integrable (fun w => Real.exp (Y 1 w)) P :=
    hExpX.congr (hEq.mono (fun _ h => congrArg Real.exp (h 1).symm))
  have hMeanY := positiveFiniteMeanOfPositiveDrift P Y D.triplet.drift
    D.triplet.gaussianVariance D.triplet.levyMeasure hY hT hExpY hupY
  have hIntX := hMeanY.1.congr (hEq.mono (fun _ h => h 1))
  let m : ℝ := ∫ w, D.X 1 w ∂P
  have hm : 0 < m := by
    dsimp [m]
    rw [integral_congr_ae (hEq.mono (fun _ h => (h 1).symm))]
    exact hMeanY.2
  refine ⟨m, hm, ?_⟩
  let M : ℝ → ℝ := fun b => ∫ w, Real.exp (b * D.X 1 w) ∂P
  have hLog := log_slope_of_nonzero_limit M m hm
    (Kyprianou.Ch06.finiteMeanRightMGFSlope P (D.X 1) hIntX hExpX)
  apply hLog.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 0 < b at hb
  dsimp [M]
  rw [(source_result81_law_positive_mgf Ω P D 1 b hb.le).2]
  simp

