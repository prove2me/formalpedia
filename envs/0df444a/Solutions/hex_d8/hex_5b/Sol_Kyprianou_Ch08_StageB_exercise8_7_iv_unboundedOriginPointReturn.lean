-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.exercise8_7_iv_unboundedOriginPointReturn
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:18:24.106395+00:00
-- url     : https://prove2.me/submissions/792fd975-8176-44fe-a3cd-b4f122186f5b

import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_65.hex_93.Thm_Kyprianou_Ch08_StageB_zeroClockFromEarlySignOscillation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

private theorem discountOneMeas : Measurable (discountedAt 1) := by
  have he : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_coe_nnreal_real.comp
      (WithTop.measurable_untopD 0)).neg
  have hEq : discountedAt 1 = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u =>
      rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]
      simp [discountedAt]
      rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const he

private theorem clockZero {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Ω → WithTop ℝ≥0) (ht : Measurable T)
    (hE : (∫ w, discountedAt 1 (T w) ∂P) = 1) : ∀ᵐ w ∂P, T w = 0 := by
  have hb (z : WithTop ℝ≥0) : 0 ≤ discountedAt 1 z ∧ discountedAt 1 z ≤ 1 := by
    cases z with
    | top => simp [discountedAt]
    | coe t =>
      change 0 ≤ Real.exp (-(1 : ℝ) * (t : ℝ)) ∧ Real.exp (-(1 : ℝ) * (t : ℝ)) ≤ 1
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
        linarith [show (0 : ℝ) ≤ t from t.coe_nonneg])⟩
  have hInt : Integrable (fun w => discountedAt 1 (T w)) P :=
    (integrable_const (1 : ℝ)).mono' (discountOneMeas.comp ht).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb (T w)).1]
        exact (hb (T w)).2)
  have hle : ∀ᵐ w ∂P, discountedAt 1 (T w) ≤ (1 : ℝ) :=
    Eventually.of_forall fun w => (hb (T w)).2
  have heq := (integral_eq_iff_of_ae_le hInt (integrable_const (1 : ℝ)) hle).mp (by
    simpa using hE)
  filter_upwards [heq] with w hw
  cases hwT : T w with
  | top =>
    have hfalse : (0 : ℝ) = 1 := by simpa [hwT,discountedAt] using hw
    norm_num at hfalse
  | coe t =>
    try rw [hwT]
    have htE : Real.exp (-(t : ℝ)) = 1 := by simpa [hwT,discountedAt] using hw
    have ht0 : (t : ℝ) = 0 := by
      have hp : -(t : ℝ) = 0 := Real.exp_injective (by simpa using htE)
      linarith
    have hz : t = 0 := Subtype.ext ht0
    simp [hz]

/-- The actual unbounded-variation Chapter 8 source has zero point-return
    clock at the origin, giving the origin formula for every discount. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (hUBV : ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    (∀ᵐ w ∂P, hitNegative D.X 0 w = 0) ∧
      ∀ p : ℝ, (∫ w, discountedAt p (hitNegative D.X 0 w) ∂P) = 1 := by
  obtain ⟨ψ, W, hψ, hW, hDown, _⟩ := source_result8_1_v2 Ω P D
  obtain ⟨F, A, hA, _⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hW0 : W 1 0 = 0 := (source_result8_6_v3 Ω P D ψ W hψ hW 1 zero_le_one).1.mpr hUBV
  have hDdown : downExpectation P D.X 1 0 = 1 := by
    rw [hDown 1 0 zero_lt_one, hW0]
    simp [Zscale]
  have hDup : (∫ w, discountedAt 1 (tauPlus D.X 0 w) ∂P) = 1 := by
    rw [(sourceUpperPassageTransformV1 Ω P D ψ hψ).2 1 zero_le_one 0 le_rfl]
    simp
  let lo := tauMinus A.X 0
  let hi := tauPlus A.X 0
  have hLoE : (∫ w, discountedAt 1 (lo w) ∂P) = 1 := by
    refine Eq.trans ?_ hDdown
    unfold downExpectation
    apply integral_congr_ae
    filter_upwards [hA] with w hw
    simp only [downExpectation, lo, shifted, zero_add, tauMinus, hw]
  have hHiE : (∫ w, discountedAt 1 (hi w) ∂P) = 1 := by
    refine Eq.trans ?_ hDup
    apply integral_congr_ae
    filter_upwards [hA] with w hw
    simp only [hi,tauPlus,hw]
  have hLm : Measurable lo :=
    (strictRuinClockMeasurableAndPredictableSurvival F A.X A.adapted A.rightCont).1
  have hHm : Measurable hi := by
    let B : ℝ≥0 → Ω → ℝ := fun t w => -A.X t w
    have hm := (strictRuinClockMeasurableAndPredictableSurvival F B
      (fun t => (A.adapted t).neg) (fun w t => (A.rightCont w t).neg)).1
    change Measurable (fun w => sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < A.X u w})
    simpa only [B, neg_lt_zero] using hm
  have hL0 := clockZero P lo hLm hLoE
  have hH0 := clockZero P hi hHm hHiE
  have hT : ∀ᵐ w ∂P, hitNegative D.X 0 w = 0 := by
    filter_upwards [hA,hL0,hH0] with w hw hl hh
    let f : ℝ≥0 → ℝ := fun t => A.X t w
    let ell : ℝ≥0 → ℝ := fun t => Function.leftLim f t
    have hLeft (t : ℝ≥0) (ht : 0 < t) : Tendsto f (𝓝[<] t) (𝓝 (ell t)) :=
      tendsto_leftLim_of_tendsto (A.leftLim w t ht)
    have hNeg (e : ℝ≥0) (he : 0 < e) :
        ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ f t < 0 := by
      have h0 : lo w < (e : WithTop ℝ≥0) := hl ▸ WithTop.coe_lt_coe.mpr he
      obtain ⟨_, ⟨t,ht,rfl,hft⟩,htl⟩ := sInf_lt_iff.mp h0
      exact ⟨t,ht,WithTop.coe_lt_coe.mp htl,hft⟩
    have hPos (e : ℝ≥0) (he : 0 < e) :
        ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ 0 < f t := by
      have h0 : hi w < (e : WithTop ℝ≥0) := hh ▸ WithTop.coe_lt_coe.mpr he
      obtain ⟨_, ⟨t,ht,rfl,hft⟩,htl⟩ := sInf_lt_iff.mp h0
      exact ⟨t,ht,WithTop.coe_lt_coe.mp htl,hft⟩
    simpa only [hitNegative,neg_zero,f,hw] using
      zeroClockFromEarlySignOscillation f ell (A.rightCont w) hLeft
        (fun t ht => A.noPosJumps w t _ ht (hLeft t ht)) hNeg hPos
  refine ⟨hT,fun p => ?_⟩
  calc
    _ = ∫ _ : Ω, (1 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [hT] with w hw
      rw [hw]
      simp [discountedAt]
    _ = 1 := by simp
