-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.half_stable_return_payoff_calculation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:17:55.794335+00:00
-- url     : https://prove2.me/submissions/541271ee-8594-43ec-8ea2-0bb6494dd121

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_87.hex_22.Thm_Kyprianou_Ch08_StageB_bvZeroReserveAllTimeRuinPayoff
import Theorems.hex_86.hex_57.Thm_Kyprianou_Ch08_StageB_fixed_largest_root_strict_upcrossing_probability
import Theorems.hex_a2.hex_da.Thm_Kyprianou_Ch08_StageB_half_stable_tilted_first_jump_moment
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_b7.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReturnProbabilityFromStoppedDeficitRestart
import Theorems.hex_91.hex_dd.Thm_AvramDividend_Classical_avram_bv_residual9_isLevyProcess_of_ae_time_sections

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Conditional on the strict-ruin return geometry, the actual half-stable
source's positive zero-visit probability is one half. The expectation is the
actual killed-reserve payoff, not the return of an auxiliary process. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (A : SpectrallyNegativeLevy P F) [SFinite A.ν]
    (D : SpectrallyNegativeModel Ω P) (hBV : A.BoundedVariation)
    (hDBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hAe : ∀ᵐ w ∂P, ∀ t, A.X t w = D.X t w)
    (hν : A.ν = D.triplet.levyMeasure)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => A.X p.1 p.2))
    (hL : Measurable[F.rightCont.predictable] (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => A.X u p.2) p.1))
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hE : ∀ β : ℝ, 0 ≤ β → A.ψ β = β - Real.sqrt (2 * β))
    (hPhi : Phi ψ 0 = 2) (hd : A.drift = 1)
    (hdD : bvDrift (-D.triplet.drift) D.triplet.levyMeasure = 1) :
    let τ := tauMinus A.X 0
    let r := fun w => (τ w).untopD 0
    (∀ᵐ w ∂(P.restrict {w | τ w ≠ ⊤}), A.X (r w) w < 0) →
    (∀ᵐ w ∂P, (∃ t : ℝ≥0, 0 < t ∧ A.X t w = 0) ↔
      (τ w ≠ ⊤ ∧ ∃ u : ℝ≥0, 0 < u ∧ 0 < A.X (r w + u) w)) →
      (P {w | hitNegative D.X 0 w ≠ ⊤}).toReal = 1 / 2 := by
  classical
  intro τ r hNeg hEvent
  have hNot : ¬ (∀ᵐ w ∂P, Antitone (fun t => A.X t w)) := by
    intro h
    apply D.excludesNegativeSubordinator
    filter_upwards [h, hAe] with w hw he
    simpa only [he] using hw
  have hRoot : A.ψ 2 = 0 := by
    rw [hE 2 (by norm_num)]
    norm_num
  have hMax (β : ℝ) (hβ : 0 ≤ β) (h0 : A.ψ β = 0) : β ≤ 2 := by
    rw [hE β hβ] at h0
    have he := sub_eq_zero.mp h0
    have hs := Real.sq_sqrt (show 0 ≤ 2 * β by positivity)
    rw [← he] at hs
    by_contra! hh
    have hpos := mul_pos (show 0 < β by linarith) (sub_pos.mpr hh)
    nlinarith
  have hPass := fixed_largest_root_strict_upcrossing_probability P F A hNot 2 (by norm_num) hRoot hMax
  have hCadlag (w : Ω) : IsCadlag (fun t => A.X t w) := by
    intro t
    refine ⟨A.rightCont w t, ?_⟩
    by_cases ht : t = 0
    · subst t
      exact ⟨0, by simp [Iio_bot]⟩
    · exact A.leftLim w t (pos_iff_ne_zero.mpr ht)
  have hLevy : IsLevyProcess A.X P :=
    avram_bv_residual9_isLevyProcess_of_ae_time_sections D.X A.X D.levy A.X_zero
      (fun _ => A.adapted.measurable) (ae_of_all P hCadlag)
      (fun t => hAe.mono fun _ hw => hw t)
  obtain ⟨hτ, _, hPr⟩ := strictRuinClockMeasurableAndPredictableSurvival F A.X A.adapted A.rightCont
  change Measurable τ at hτ
  have hPay := bvZeroReserveAllTimeRuinPayoff P A hBV (by simp [hd]) D hDBV hAe hν hJ ψ W hψ hW
    0 le_rfl hτ hL hPr
  try dsimp only at hPay
  rw [hPhi, hdD] at hPay
  have hMom := half_stable_tilted_first_jump_moment A hBV hd hE
  rw [← hν] at hPay
  have hPay' : (∫⁻ w, if τ w = ⊤ then 0 else ENNReal.ofReal (Real.exp (2 * A.X (r w) w)) ∂P) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
    simpa [τ, r, hMom] using hPay
  have hClocks (w : Ω) : sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      u = (t : WithTop ℝ≥0) ∧ 0 < t ∧ A.X t w < 0} = τ w := by
    unfold τ tauMinus
    apply congrArg sInf
    ext t
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨u, he, hu, hn⟩
      exact ⟨u, hu, he.symm, hn⟩
    · rintro ⟨u, hu, he, hn⟩
      exact ⟨u, he.symm, hu, hn⟩
  have hrst := bvZeroReturnProbabilityFromStoppedDeficitRestart P A.X hLevy hJ hCadlag A.rightCont
    2 hPass
  try dsimp only at hrst
  simp only [hClocks] at hrst
  specialize hrst hτ hNeg hEvent
  have hProb : P {w | ∃ t : ℝ≥0, 0 < t ∧ A.X t w = 0} = ENNReal.ofReal (1 / 2 : ℝ) := by
    have hEm : MeasurableSet {w | τ w ≠ ⊤} :=
      ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hτ).compl
    rw [hrst, ← lintegral_indicator hEm]
    convert hPay' using 1
    apply lintegral_congr
    intro w
    by_cases hw : τ w = ⊤
    · have hn : w ∉ {w | τ w ≠ ⊤} := by exact fun he => he hw
      rw [Set.indicator_of_notMem hn, if_pos hw]
    · have hm : w ∈ {w | τ w ≠ ⊤} := hw
      rw [Set.indicator_of_mem hm, if_neg hw]
  have hevent : {w | hitNegative D.X 0 w ≠ ⊤} =ᵐ[P] {w | ∃ t : ℝ≥0, 0 < t ∧ A.X t w = 0} := by
    filter_upwards [hAe] with w hw
    change (hitNegative D.X 0 w ≠ ⊤) = (∃ t : ℝ≥0, 0 < t ∧ A.X t w = 0)
    apply propext
    constructor
    · intro ht
      by_contra he
      apply ht
      have hset : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ D.X u w = -(0 : ℝ)} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, neg_zero]
        rintro ⟨u, hu, _, hz⟩
        exact he ⟨u, hu, (hw u).trans hz⟩
      change sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
        0 < u ∧ (u : WithTop ℝ≥0) = t ∧ D.X u w = -(0 : ℝ)} = ⊤
      rw [hset, sInf_empty]
    · rintro ⟨t, ht, hz⟩
      have hle : hitNegative D.X 0 w ≤ (t : WithTop ℝ≥0) := by
        apply sInf_le
        exact ⟨t, ht, rfl, by simpa [← hw t] using hz⟩
      exact (hle.trans_lt (WithTop.coe_lt_top t)).ne
  rw [measure_congr hevent, hProb, ENNReal.toReal_ofReal (by norm_num)]
