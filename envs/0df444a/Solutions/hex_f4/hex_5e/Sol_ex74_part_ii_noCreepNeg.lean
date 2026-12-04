-- Prove2me | solution 1 for ex74_part_ii_noCreepNeg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:37:05.759407+00:00
-- url     : https://prove2.me/submissions/68296db8-5dc6-40f6-97a0-948b1dfdd804

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_d7.hex_0f.Thm_Kyprianou_Ch06_WorkerA_uniformSignedMarginalsForceBothRegular

import Theorems.hex_8c.hex_93.Thm_ex74_part_i_noCreep
import Theorems.hex_c3.hex_08.Thm_stableWeakPositivityAndMarginalsUnderReflectionV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (Pi U : Measure Real)
    (b : Real) (sigma2 : NNReal)
    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hRho : 0 < rho ∧ rho < 1)
    (hNoSubordinator : (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => -X t omega)))
    (hPositiveJumps : 0 < Pi (Set.Ioi 0))
    (hStableScaling : ∀ t : NNReal, 0 < t ->
       ∀ B : Set Real, MeasurableSet B ->
         P {omega | X t omega ∈ B} =
           P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t ->
       P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hAscendingPotential : ∀ B : Set Real, MeasurableSet B ->
       U B = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega ∈ B}
         ∂volume) :
    (Pi (Set.Iio 0) ≠ 0 ->
       ∀ x : Real, 0 < x ->
         Kyprianou.Ch05.creepingProbability
           P (fun t omega => -X t omega)
           (fun _ => (⊤ : WithTop NNReal)) x = 0) := by
  intro Hneg x hx
  let Ωc := NullMeasurableSpace Omega P
  let Q := P.completion
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  letI : Q.IsComplete := Measure.completion.isComplete P
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  let Xlc : NNReal → Ωc → ℝ := fun t w => Xleft t w
  let Y : NNReal → Ωc → ℝ := fun t w => -Xc t w
  let Yleft : NNReal → Ωc → ℝ := fun t w => -Xlc t w
  let ν : Measure ℝ := Pi.map (fun z : ℝ => -z)
  obtain ⟨hXc,hTc,hLc⟩ :=
    realLevyTripletAndLeftVersionPreservedByCompletionV1 P X Xleft b sigma2 Pi hX hTriplet hLeft
  have hY : IsRealLevyProcess Q Y := Kyprianou.Ch07.realLevyProcessNegation Q Xc hXc
  have hTY : IsLevyKhintchineTriplet Q Y (-b) sigma2 ν :=
    (realLevyTripletReflectedV1 Q Xc b sigma2 Pi hTc).1
  have hLY : Kyprianou.Ch05.IsLeftLimitVersion Q Y Yleft := by
    unfold Kyprianou.Ch05.IsLeftLimitVersion at hLc ⊢
    filter_upwards [hLc] with w hw t ht
    exact (hw t ht).neg
  have hν : 0 < ν (Ioi 0) := by
    unfold ν
    rw [Measure.map_apply measurable_neg]
    · have he : (fun z : ℝ => -z) ⁻¹' Ioi 0 = Iio 0 := by ext z; simp
      rw [he]
      exact bot_lt_iff_ne_bot.mpr Hneg
    · exact measurableSet_Ioi
  have hPosc : ∀ t : NNReal, 0 < t →
      Q {w | 0 ≤ Xc t w} = ENNReal.ofReal rho := by
    intro t ht
    exact (P.completion_apply {w : Omega | 0 ≤ X t w}).trans (hPositivity t ht)
  have hStablec : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      Q {w | Xc t w ∈ B} = Q {w | ((t:ℝ)^(1/alpha))*Xc 1 w ∈ B} := by
    intro t ht B hB
    exact (P.completion_apply {w : Omega | X t w ∈ B}).trans
      ((hStableScaling t ht B hB).trans
        (P.completion_apply {w : Omega | ((t:ℝ)^(1/alpha))*X 1 w ∈ B}).symm)
  obtain ⟨hStrict,hYPos,hYStable⟩ :=
    stableWeakPositivityAndMarginalsUnderReflectionV1 Q Xc alpha rho hXc hRho hStablec hPosc
  have hNeg : ∀ t : NNReal, 0 < t → Q {w | Xc t w < 0} = ENNReal.ofReal (1-rho) := by
    intro t ht
    have he : {w | Xc t w < 0} = {w | 0 ≤ Xc t w}ᶜ := by ext w; simp
    rw [he,measure_compl (measurableSet_le measurable_const (hXc.1 t)) (measure_ne_top _ _),
      measure_univ,hPosc t ht,ENNReal.ofReal_sub 1 hRho.1.le,ENNReal.ofReal_one]
  let c := min rho (1-rho)
  have hc : 0 < c := lt_min hRho.1 (sub_pos.mpr hRho.2)
  have hBoth := Kyprianou.Ch06.WorkerA.uniformSignedMarginalsForceBothRegular Q Xc hXc c hc
    (fun t ht => by
      have hp : 0 ≤ 1-rho := sub_nonneg.mpr hRho.2.le
      exact ⟨by change c ≤ (Q _).toReal; rw [hStrict t ht,ENNReal.toReal_ofReal hRho.1.le]; exact min_le_left _ _,
        by change c ≤ (Q _).toReal; rw [hNeg t ht,ENNReal.toReal_ofReal hp]; exact min_le_right _ _⟩)
  have hOpp : IsRegularFor Q Y 0 (Ioi 0) := by
    have hEq (w : Ωc) : firstEntranceTime Y 0 (Ioi 0) w =
        firstEntranceTime Xc 0 (Iio 0) w := by
      have he : {t : NNReal | 0<t ∧ 0+Y t w ∈ Ioi 0} =
          {t : NNReal | 0<t ∧ 0+Xc t w ∈ Iio 0} := by ext t; simp [Y]
      unfold firstEntranceTime
      rw [he]
    unfold IsRegularFor
    simpa only [IsRegularFor,hEq] using hBoth.2
  have hClosed (Z : NNReal → Ωc → ℝ) (hR : IsRegularFor Q Z 0 (Ioi 0)) :
      IsRegularFor Q Z 0 (Ici 0) := by
    unfold IsRegularFor at hR ⊢
    apply le_antisymm (prob_le_one) ?_
    rw [← hR]
    apply measure_mono
    intro w hw
    change firstEntranceTime Z 0 (Ioi 0) w = 0 at hw
    change firstEntranceTime Z 0 (Ici 0) w = 0
    apply le_antisymm _ (show (0 : WithTop NNReal) ≤ _ from bot_le)
    rw [← hw]
    unfold firstEntranceTime
    apply sInf_le_sInf
    exact Set.image_mono (fun t ht => ⟨ht.1, mem_Ici.mpr (mem_Ioi.mp ht.2).le⟩)
  obtain ⟨G,La,Ld,_,hLa,hLd⟩ := simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
    Q Xc hXc (hClosed Xc hBoth.1) (hClosed Y hOpp)
  have hLm (t : NNReal) : Measurable (Ld t) := (hLd.2.2.1 t).mono (hLd.1.2 t) le_rfl
  have hMono : ∀ᵐ w ∂Q, Monotone (fun t => Ld t w) := hLd.2.2.2.1.mono (fun w hw => hw.2.1)
  obtain ⟨V,hV⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1 Q Y Ld hY hLm hMono
  let Udown : Measure ℝ := V.map Prod.snd
  have hPotential : ∀ B : Set ℝ, MeasurableSet B → Udown B =
      ∫⁻ s : ℝ in Ici 0, Q {w | let tau := inverseLocalTime Ld s.toNNReal w
        tau ≠ ⊤ ∧ runningMaximum Y (tau.untopD 0) w ∈ B} ∂volume := by
    intro B hB
    unfold Udown
    rw [Measure.map_apply measurable_snd hB, hV _ (measurable_snd hB)] <;> rfl
  have hBothNon : (¬ ∀ᵐ w ∂Q, Monotone (fun t : NNReal => Y t w)) ∧
      (¬ ∀ᵐ w ∂Q, Monotone (fun t : NNReal => -Y t w)) := by
    have hBack (p : Ωc → Prop) (hh : ∀ᵐ w ∂Q, p w) : ∀ᵐ w : Omega ∂P, p w := by
      change ∀ᵐ w ∂P.completion, p w at hh
      rwa [Measure.ae_completion] at hh
    exact ⟨fun H => hNoSubordinator.2 (hBack _ H), fun H =>
      hNoSubordinator.1 (by simpa [Y,Xc] using hBack _ H)⟩
  have hYρ : 0 < 1-rho ∧ 1-rho < 1 := by constructor <;> linarith [hRho.1,hRho.2]
  have hz := ex74_part_i_noCreep Q Y Yleft (fun t => G t) Ld ν Udown (-b) sigma2 alpha (1-rho)
    hY hTY hLY hAlpha hYρ hBothNon hν hYStable hYPos hLd hPotential x hx
  unfold Kyprianou.Ch05.creepingProbability at hz ⊢
  simp only [Q,P.completion_apply,Y,Xc] at hz
  exact hz
