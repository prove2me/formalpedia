-- Prove2me | solution 1 for realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:42:51.032468+00:00
-- url     : https://prove2.me/submissions/92ca3a17-6303-450f-909e-d87214f6641f

import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem compoundPoissonReflectsAux
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (h : IsCompoundPoissonProcess P X) :
    IsCompoundPoissonProcess P (fun t w => -X t w) := by
  rcases h with h0|⟨r,N,Y,hr,hN,hY,hLaw,hSum,hMarks,hInd,hInc,hNInd,hCross⟩
  · left
    filter_upwards [h0] with w hw
    intro t
    simp [hw t]
  · right
    let J (i : ℕ) (w : Ω) := -Y i w
    have hm : Measurable (fun z : ℝ => -z) := measurable_id.neg
    refine ⟨r,N,J,hr,hN,fun i => (hY i).neg,hLaw,?_,?_,?_,hInc,hNInd,?_⟩
    · filter_upwards [hSum] with w hw
      intro t
      simp only [J,Finset.sum_neg_distrib,hw t]
    · intro i j
      change P.map ((fun z : ℝ => -z) ∘ Y i) =
        P.map ((fun z : ℝ => -z) ∘ Y j)
      rw [← Measure.map_map hm (hY i),← Measure.map_map hm (hY j),hMarks i j]
    · intro n A hA
      exact hInd n (fun i => (fun z : ℝ => -z) ⁻¹' A i)
        (fun i => (hA i).preimage hm)
    · intro k n ts counts A hA
      exact hCross k n ts counts (fun i => (fun z : ℝ => -z) ⁻¹' A i)
        (fun i => (hA i).preimage hm)

private theorem closedOfOpenRegularAux
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (h : IsRegularFor P X 0 (Ioi 0)) :
    IsRegularFor P X 0 (Ici 0) := by
  unfold IsRegularFor at h ⊢
  apply le_antisymm
  · simpa using (measure_mono (subset_univ {w | firstEntranceTime X 0 (Ici 0) w = 0}) :
      P {w | firstEntranceTime X 0 (Ici 0) w = 0} ≤ P univ)
  · rw [← h]
    apply measure_mono
    intro w hw
    change firstEntranceTime X 0 (Ioi 0) w = 0 at hw
    change firstEntranceTime X 0 (Ici 0) w = 0
    refine le_antisymm ?_ (show (0 : WithTop NNReal) ≤ _ from bot_le)
    change firstEntranceTime X 0 (Ici 0) w ≤ (0:WithTop NNReal)
    rw [← hw]
    unfold firstEntranceTime
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    refine sInf_le ⟨t,⟨ht.1,?_⟩,rfl⟩
    change (0:ℝ) ≤ 0 + X t w
    exact le_of_lt (show (0:ℝ) < 0 + X t w from ht.2)

private theorem reflectedSmallVariationMassAux (ν : Measure ℝ) :
    (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂(ν.map (fun z : ℝ => -z))) =
      ∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂ν := by
  let A : Set ℝ := {z | |z| < 1}
  let f (z : ℝ) := ENNReal.ofReal |z|
  have hA : MeasurableSet A := measurableSet_lt continuous_abs.measurable measurable_const
  have hf : Measurable f := ENNReal.measurable_ofReal.comp continuous_abs.measurable
  have hn : Measurable (fun z : ℝ => -z) := measurable_id.neg
  change (∫⁻ z in A, f z ∂(ν.map (fun z : ℝ => -z))) = ∫⁻ z in A, f z ∂ν
  calc
    _ = ∫⁻ z, A.indicator f z ∂(ν.map (fun z : ℝ => -z)) :=
      (lintegral_indicator hA f).symm
    _ = ∫⁻ z : ℝ, A.indicator f (-z) ∂ν := lintegral_map (hf.indicator hA) hn
    _ = ∫⁻ z, A.indicator f z ∂ν := by
      apply lintegral_congr
      intro z
      simp only [A,f,Set.indicator_apply,Set.mem_setOf_eq,abs_neg]
    _ = _ := lintegral_indicator hA f

/-- Unbounded variation forces both actual closed half-lines to be
regular, so actual upward and downward ladders can use one completed
natural filtration. No fluctuation moment or clock scale is assumed. -/
theorem solution
    {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 ν)
    (hUV : ¬ (sigma2 = 0 ∧
      (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂ν) < ⊤)) :
    IsRegularFor P X 0 (Ici 0) ∧
    IsRegularFor P (fun t w => -X t w) 0 (Ici 0) ∧
    ∃ (F : Filtration NNReal m) (Lup Ldown : NNReal → Ω → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t=0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X Lup ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) (fun t w => -X t w) Ldown := by
  let Y (t : NNReal) (w : Ω) := -X t w
  let μ := ν.map (fun z : ℝ => -z)
  have hY : IsRealLevyProcess P Y := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hNY : ¬ IsCompoundPoissonProcess P Y := by
    intro hc
    apply hNC
    simpa only [Y,neg_neg] using compoundPoissonReflectsAux P Y hc
  have hT : IsLevyKhintchineTriplet P Y (-b) sigma2 μ :=
    (realLevyTripletReflectedV1 P X b sigma2 ν hTriplet).1
  have hV : ¬ (sigma2 = 0 ∧ (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂μ) < ⊤) := by
    simpa only [μ,reflectedSmallVariationMassAux] using hUV
  have openSide (Z : NNReal → Ω → ℝ) (c : ℝ) (π : Measure ℝ)
      (hl : IsRealLevyProcess P Z) (hn : ¬ IsCompoundPoissonProcess P Z)
      (ht : IsLevyKhintchineTriplet P Z c sigma2 π)
      (hv : ¬ (sigma2 = 0 ∧ (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂π) < ⊤)) :
      IsRegularFor P Z 0 (Ioi 0) := by
    let d := c - ∫ z : ℝ in {z | |z| < 1}, z ∂π
    have H := positiveHalfLineRegularityClassification P Z c d sigma2 π hl ht (fun _ => rfl) hn
    exact H.1.mpr (H.2.mpr (Or.inl hv))
  have hUp := closedOfOpenRegularAux P X (openSide X b ν hX hNC hTriplet hUV)
  have hDown := closedOfOpenRegularAux P Y (openSide Y (-b) μ hY hNY hT hV)
  exact ⟨hUp,hDown,simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1 P X hX hUp hDown⟩
