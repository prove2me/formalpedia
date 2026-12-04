-- Prove2me | solution 1 for actualAndGenuineCompanionOvershootsShareRestrictedRenewalKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T01:23:07.092005+00:00
-- url     : https://prove2.me/submissions/3aa54a74-3381-4d8c-ab86-1c966f169881

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_04.hex_76.Thm_actualOriginalPositiveOvershootSelectedTimeKernelFromUnitTimeNormalisationV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_32.hex_cd.Thm_actualAscendingPotentialAgreesWithGenuineKilledLadderPotentialV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Theorems.hex_59.hex_5a.Thm_actualAscendingTimeTiltFiniteFromUnitTimeClockNormalizationV1
import Theorems.hex_83.hex_a6.Thm_commonAscendingRenewalUnitTimeBandPositiveFiniteV1
import Theorems.hex_4c.hex_f6.Thm_sameRawStoppedLawEquatesSelectedActualAndModelOvershootsV1
import Theorems.hex_b8.hex_bd.Thm_nonnegativeGenuineLadderSelectedOvershootKernelV1
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped ENNReal NNReal Classical

private theorem nonnegativeBivariateLevyMeasurePositiveHeightTailsFiniteV1
    (Mu : Measure (ℝ × ℝ))
    (hSupp : Mu ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)))ᶜ = 0)
    (hInt : (∫⁻ z, ENNReal.ofReal (min (1:ℝ) (z.1+z.2)) ∂Mu) < ⊤)
    (At : Set NNReal) (hAt : MeasurableSet At) (d : ℝ) (hd : 0 < d) :
    let c (z : ℝ × ℝ) : NNReal × ℝ := (z.1.toNNReal,z.2)
    (Mu.map c) {p | p.1 ∈ At ∧ d < p.2} < ⊤ := by
  classical
  dsimp only
  let c (z : ℝ × ℝ) : NNReal × ℝ := (z.1.toNNReal,z.2)
  have hc : Measurable c :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  let B : Set (NNReal × ℝ) := {p | p.1 ∈ At ∧ d < p.2}
  have hB : MeasurableSet B := (hAt.preimage measurable_fst).inter
    (measurableSet_Ioi.preimage measurable_snd)
  let S := (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))
  let D := (c ⁻¹' B) ∩ S
  have hD : MeasurableSet D := (hB.preimage hc).inter (measurableSet_Ici.prod measurableSet_Ici)
  have hE : Mu (c ⁻¹' B) = Mu D := by
    apply measure_congr
    have hA : ∀ᵐ z ∂Mu, z ∈ S := ae_iff.mpr hSupp
    filter_upwards [hA] with z hz
    change (z ∈ c ⁻¹' B) = (z ∈ c ⁻¹' B ∧ z ∈ S)
    exact propext ⟨fun h => ⟨h,hz⟩,And.left⟩
  let W := ENNReal.ofReal (min (1:ℝ) d)
  have hW : 0 < W := ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hd)
  have hL : W * Mu D ≤ ∫⁻ z, ENNReal.ofReal (min (1:ℝ) (z.1+z.2)) ∂Mu := by
    have hh : W * Mu D = ∫⁻ z, D.indicator (fun _ => W) z ∂Mu := by
      rw [lintegral_indicator hD,lintegral_const,Measure.restrict_apply_univ]
    rw [hh]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      apply ENNReal.ofReal_le_ofReal
      apply min_le_min le_rfl
      exact (show d < z.2 from hz.1.2).le.trans (le_add_of_nonneg_left hz.2.1)
    · simp [indicator_of_notMem hz]
  have hFin : Mu D < ⊤ := by
    by_contra! hn
    have he : Mu D = ⊤ := top_le_iff.mp hn
    rw [he,ENNReal.mul_top hW.ne'] at hL
    exact hInt.not_ge hL
  rw [Measure.map_apply hc hB,hE]
  exact hFin

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (Lup Ldown : NNReal → Ω → NNReal)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ) (Uhat : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) = 1)
    (hUhat : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      Uhat B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum (fun t w => -X t w) (t.untopD 0) w) ∈ B} ∂volume)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (η dT dH : ℝ) (ν : Measure (ℝ × ℝ))
    (hZ : IsBivariateSubordinator Q Z) (hZ0 : ∀ w, Z 0 w = (0,0))
    (hEm : Measurable E) (hE0 : Q {w | (0:WithTop NNReal) < E w} = 1)
    (hν0 : ν {(0,0)} = 0)
    (hBiv : IsKilledBivariateSubordinator Q
      (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH ν)
    (hStat : ∀ s t : NNReal,
      Q.map (fun w => (((Z (s+t) w).1:ℝ)-(Z s w).1,((Z (s+t) w).2:ℝ)-(Z s w).2)) =
        Q.map (fun w => (((Z t w).1:ℝ),((Z t w).2:ℝ))))
    (hInd : ∀ (n : ℕ) (ts : Fin (n+1) → NNReal), Monotone ts →
      iIndepFun (fun i : Fin n => fun w =>
        (((Z (ts i.succ) w).1:ℝ)-(Z (ts i.castSucc) w).1,
          ((Z (ts i.succ) w).2:ℝ)-(Z (ts i.castSucc) w).2)) Q) :
    let Ωc := NullMeasurableSpace Ω P
    let Xc (t : NNReal) (w : Ωc) := X t w
    let Fc (t : NNReal) : MeasurableSpace Ωc := F t
    let Lc (t : NNReal) (w : Ωc) := Lup t w
    let D (w : Ωc) := sSup ((fun t : NNReal => (Lc t w:WithTop NNReal)) '' univ)
    let A (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime Lc s w,(runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
    let nν := ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
    IsRealLevyProcess P.completion Xc → IsAdmissibleLocalTimeAtMaximum P.completion Fc Xc Lc →
    Measurable D → Measurable A → Measurable B →
    Measure.map A P.completion = Measure.map B Q →
    Measure.map (fun w => (D w,A w)) P.completion = Measure.map (fun w => (E w,B w)) Q →
    ∀ (At : Set NNReal), MeasurableSet At → ∃ U : Measure ℝ,
      (∀ x > (0:ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤) ∧
      (∀ d > (0:ℝ), nν {p | p.1 ∈ At ∧ d < p.2} < ⊤) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        (∫⁻ g in Icc 0 x, nν {p | p.1 ∈ At ∧ y+x-g < p.2} ∂U) =
          ∫⁻ g in Icc 0 x,
            ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2}, Pi (Ioi (y+x-g+p.2)) ∂Uhat ∂U) := by
  classical
  dsimp only
  intro hXc hLc hD hA hB hMarg hJoint
  let Ωc := NullMeasurableSpace Ω P
  let R := P.completion
  letI : IsProbabilityMeasure R := ⟨measure_univ (μ := P)⟩
  letI : R.IsComplete := Measure.completion.isComplete P
  let Xc (t : NNReal) (w : Ωc) := X t w
  let Fc (t : NNReal) : MeasurableSpace Ωc := F t
  let Lc (t : NNReal) (w : Ωc) := Lup t w
  let D (w : Ωc) := sSup ((fun t : NNReal => (Lc t w:WithTop NNReal)) '' univ)
  let A (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D w then
      (inverseLocalTime Lc s w,(runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal)
    else (⊤,⊤)
  let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
  obtain ⟨U,hU,hOrig⟩ := actualOriginalPositiveOvershootSelectedTimeKernelFromUnitTimeNormalisationV1
    P X F Lup Ldown b sigma2 Pi Uhat hX hNC hTriplet hUp hDown hUhat hScale
  have hUc : ∀ H : Set (NNReal × ℝ), MeasurableSet H →
      U H = ∫⁻ s : ℝ in Ici 0, R {w | let t := inverseLocalTime Lc s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum Xc (t.untopD 0) w) ∈ H} ∂volume := by
    intro H hH
    rw [hU H hH]
    exact lintegral_congr fun r => (P.completion_apply _).symm
  have hM := (realLevyRunningMaximumPathwiseControlsV1 R Xc hXc).mono (fun _ hw => hw.2.2.2.1)
  have hPot := actualAscendingPotentialAgreesWithGenuineKilledLadderPotentialV1
    R Q Xc Lc Z E U hUc hM hEm hZ.1 hA hMarg
  obtain ⟨κ,hκ,_,_⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X Lup hX hUp
  have hNeg := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨kHat,hkHat,_,_⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F (fun t w => -X t w) Ldown hNeg hDown
  have hLm (t : NNReal) : Measurable (Lup t) := (hUp.2.2.1 t).mono (hUp.1.2 t) le_rfl
  have hKm (t : NNReal) : Measurable (Ldown t) := (hDown.2.2.1 t).mono (hDown.1.2 t) le_rfl
  have hLmono := hUp.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hKmono := hDown.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hTilt := actualAscendingTimeTiltFiniteFromUnitTimeClockNormalizationV1
    P X Lup Ldown U Uhat hX hNeg hLm hKm hLmono hKmono hU hUhat κ kHat hκ hkHat hScale
  let As : Set NNReal := Icc 0 1
  have hAs : MeasurableSet As := measurableSet_Icc
  have hCommon := commonAscendingRenewalUnitTimeBandPositiveFiniteV1 Q Z E hZ hEm hE0 U hPot hTilt
  have hPair : Measurable (fun w : Ωc => (D w,A w)) := hD.prodMk hA
  have hPair' : Measurable (fun w : Γ => (E w,B w)) := hEm.prodMk hB
  have hNNImage (H : Set NNReal) (hH : MeasurableSet H) :
      MeasurableSet ((fun s : NNReal => (s:ℝ)) '' H) := by
    have he : (fun s : NNReal => (s:ℝ)) '' H = {z : ℝ | 0 ≤ z ∧ z.toNNReal ∈ H} := by
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨NNReal.zero_le_coe,by simpa⟩
      · rintro ⟨hz,hm⟩
        exact ⟨z.toNNReal,hm,Real.coe_toNNReal _ hz⟩
    rw [he]
    exact measurableSet_Ici.inter (hH.preimage continuous_real_toNNReal.measurable)
  have hb := hBiv
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,hi,_⟩ := hb
  intro At hAt
  let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
  refine ⟨V,hCommon,fun d hd => nonnegativeBivariateLevyMeasurePositiveHeightTailsFiniteV1
    ν hs hi At hAt d hd,?_⟩
  intro x y hx hy
  have hModel := nonnegativeGenuineLadderSelectedOvershootKernelV1 Q Z E η dT dH ν U
    hZ hBiv hStat hInd hν0 hPot At As hAt hAs x y hx hy
  have hSame := sameRawStoppedLawEquatesSelectedActualAndModelOvershootsV1 R Q
    Xc Fc Lc hXc hLc Z E hZ hZ0 hE0 x y hx hy At As (hNNImage At hAt) (hNNImage As hAs)
      hPair hPair' hJoint
  have hK := hOrig At As hAt hAs x y hx hy
  exact hModel.symm.trans (hSame.symm.trans ((P.completion_apply _).trans hK))
