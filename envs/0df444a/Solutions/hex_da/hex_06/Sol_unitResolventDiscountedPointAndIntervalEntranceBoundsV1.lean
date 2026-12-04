-- Prove2me | solution 1 for unitResolventDiscountedPointAndIntervalEntranceBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:45:07.676915+00:00
-- url     : https://prove2.me/submissions/80ba00eb-ac17-43b7-9fcc-512b60521556

import Mathlib
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1) :
    ∃ (h : ℝ → ℝ≥0∞) (G : ℕ → ℝ → ℝ≥0∞), Measurable h ∧
      (∀ x, (0 < h x) ↔ (0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})) ∧
      (∀ n, Measurable (G n)) ∧ (∀ n x, G n x ≤ 1) ∧
      (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (h x))) ∧
      (∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
        h x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r))) ∧
      (∀ n, ∀ᵐ x ∂volume, let r := ((2:ℝ)^(n+1))⁻¹
        M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r))) := by
  have rateOneObservationTimeIsAlmostSurelyPositiveV1 :
      ∀ᵐ t : ℝ ∂expMeasure 1, 0 < t := by
    have hs : {t : ℝ | ¬ 0 < t} = Iio 0 ∪ {0} := by
      apply Set.ext
      intro t
      change (¬ 0 < t) ↔ t < 0 ∨ t = 0
      exact not_lt.trans le_iff_lt_or_eq
    rw [ae_iff,hs]
    have he : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
    apply measure_union_null
    · rw [he,withDensity_apply _ measurableSet_Iio]
      exact lintegral_exponentialPDF_of_nonpos le_rfl
    · rw [he]
      apply withDensity_absolutelyContinuous
      exact measure_singleton 0

  have rateOneResolventAsMeasurablePathOccupationTestV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hm : ∀ t, Measurable (X t))
      (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (M : Measure ℝ)
      (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
        ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1)
      (E : ((NNReal → ℝ) × NNReal) → ℝ) (hE : Measurable E)
      (hEval : ∀ (f : NNReal → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t, E (f,t) = f t) (B : Set ℝ) (hB : MeasurableSet B) :
      M B = ∫⁻ f : NNReal → ℝ, ∫⁻ t : ℝ,
        B.indicator (fun _ => (1:ℝ≥0∞)) (E (f,t.toNNReal)) ∂expMeasure 1
        ∂P.map (fun w t => X t w) := by
    let V := expMeasure 1
    letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
    let J (f : NNReal → ℝ) (t : ℝ) :=
      B.indicator (fun _ => (1:ℝ≥0∞)) (E (f,t.toNNReal))
    have hJ : Measurable (Function.uncurry J) :=
      (measurable_const.indicator hB).comp (hE.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp measurable_snd)))
    have hv : Measurable (fun f => ∫⁻ t, J f t ∂V) := Measurable.lintegral_prod_right hJ
    let Y := fun w t => X t w
    have hY : Measurable Y := measurable_pi_lambda _ hm
    have hJ' : Measurable (Function.uncurry (fun w : Ω => J (Y w))) :=
      hJ.comp ((hY.comp measurable_fst).prodMk measurable_snd)
    change M B = ∫⁻ f, (∫⁻ t, J f t ∂V) ∂P.map Y
    rw [lintegral_map hv hY,lintegral_lintegral_swap hJ'.aemeasurable,hM B hB]
    apply lintegral_congr
    intro t
    have hh : ∀ᵐ w ∂P, J (Y w) t =
        (X t.toNNReal ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) w := by
      filter_upwards [hr] with w hw
      have h := hEval (Y w) hw t.toNNReal
      by_cases hmem : X t.toNNReal w ∈ B
      · simp [J,h,Y,hmem,indicator_of_mem]
      · simp [J,h,Y,hmem,indicator_of_notMem]
    rw [lintegral_congr_ae hh,lintegral_indicator (hB.preimage (hm _)),
      lintegral_one,Measure.restrict_apply_univ]
    rfl

  have separateFiniteTimeAndFutureWeightsFactorOfJointProductLawV1
      {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
      (Q : Measure Ω) [IsFiniteMeasure Q] (W : Measure B) [IsFiniteMeasure W]
      (T : Ω → A) (Z : Ω → B)
      (hT : AEMeasurable T Q) (hZ : AEMeasurable Z Q)
      (hLaw : Q.map (fun w => (T w,Z w)) = (Q.map T).prod W)
      (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ w, f (T w) * g (Z w) ∂Q) = (∫⁻ w, f (T w) ∂Q) * (∫⁻ z, g z ∂W) := by
    let k (p : A × B) := f p.1 * g p.2
    have hk : Measurable k := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    calc
      _ = ∫⁻ p, k p ∂Q.map (fun w => (T w,Z w)) :=
        (lintegral_map' hk.aemeasurable (hT.prodMk hZ)).symm
      _ = ∫⁻ p, k p ∂(Q.map T).prod W := by rw [hLaw]
      _ = (∫⁻ t, f t ∂Q.map T) * (∫⁻ z, g z ∂W) :=
        lintegral_prod_mul hf.aemeasurable hg.aemeasurable
      _ = _ := by rw [lintegral_map' hf.aemeasurable hT]

  have exponentialRateOneTailShiftFactorsDiscountV1
      (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ t in Ici a, f (t-a) ∂expMeasure 1) =
        ENNReal.ofReal (Real.exp (-a)) * ∫⁻ u, f u ∂expMeasure 1 := by
    let c := ENNReal.ofReal (Real.exp (-a))
    let p := exponentialPDF 1
    have hp : Measurable p := by
      exact (measurable_exponentialPDFReal 1).ennreal_ofReal
    have he : expMeasure 1 = volume.withDensity p := rfl
    have h' (u : ℝ) : (Ici a).indicator (fun t => p t * f (t-a)) (u+a) = c * (p u * f u) := by
      by_cases hu : 0 ≤ u
      · rw [indicator_of_mem (show u+a ∈ Ici a from mem_Ici.mpr (le_add_of_nonneg_left hu))]
        have hua : 0 ≤ u+a := add_nonneg hu ha
        have heq : -(u+a) = -a + -u := by ring
        have hsub : u+a-a = u := by ring
        simp only [p, exponentialPDF_of_nonneg hu, exponentialPDF_of_nonneg hua, one_mul,
          heq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg (-a)), hsub, c, mul_assoc]
      · have hu' := lt_of_not_ge hu
        rw [indicator_of_notMem (show u+a ∉ Ici a from not_le.mpr (add_lt_of_neg_left _ hu'))]
        simp [p,exponentialPDF_of_neg hu']
    have hf' : Measurable (fun t : ℝ => f (t-a)) := hf.comp (measurable_id.sub measurable_const)
    rw [he, setLIntegral_withDensity_eq_setLIntegral_mul volume hp
      hf' measurableSet_Ici, lintegral_withDensity_eq_lintegral_mul _ hp hf,
      ← lintegral_indicator measurableSet_Ici]
    change (∫⁻ t, (Ici a).indicator (fun t => p t * f (t-a)) t) =
      c * ∫⁻ u, p u * f u
    have hv := lintegral_add_right_eq_self (μ := volume)
      ((Ici a).indicator (fun t => p t * f (t-a))) a
    rw [← hv]
    simp_rw [h']
    exact lintegral_const_mul'' _ (hp.mul hf).aemeasurable

  have unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hm : ∀ t, Measurable (X t))
      (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (M : Measure ℝ)
      (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
        ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1)
      (S : Ω → NNReal) (hS : Measurable S) (A : Set Ω) (hA : MeasurableSet A)
      (hLaw : (P.restrict A).map (fun w => (S w,fun u => X (S w+u) w-X (S w) w)) =
        ((P.restrict A).map S).prod (P.map (fun w u => X u w)))
      (B D L : Set ℝ) (hB : MeasurableSet B) (hD : MeasurableSet D) (hL : MeasurableSet L)
      (hShiftLower : ∀ᵐ w ∂P.restrict A, ∀ u,
        X (S w+u) w-X (S w) w ∈ L → X (S w+u) w ∈ B)
      (hShiftUpper : ∀ᵐ w ∂P.restrict A, ∀ u,
        X (S w+u) w ∈ B → X (S w+u) w-X (S w) w ∈ D) :
      let d := ∫⁻ w, ENNReal.ofReal (Real.exp (-((S w:NNReal):ℝ))) ∂P.restrict A
      d * M L ≤ M B ∧
        ((∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) → M B ≤ d * M D) := by
    classical
    let V := expMeasure 1
    letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
    let Q := P.restrict A
    let Y (w : Ω) (u : NNReal) := X u w
    let Z (w : Ω) (u : NNReal) := X (S w+u) w-X (S w) w
    let k (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
    let d := ∫⁻ w, k (S w) ∂Q
    have hY : Measurable Y := measurable_pi_lambda _ hm
    obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let J (C : Set ℝ) (f : NNReal → ℝ) (t : ℝ) : ℝ≥0∞ :=
      C.indicator (fun _ => 1) (E (f,t.toNNReal))
    let K (C : Set ℝ) (f : NNReal → ℝ) := ∫⁻ t, J C f t ∂V
    have hJ (C : Set ℝ) (hC : MeasurableSet C) : Measurable (Function.uncurry (J C)) :=
      (measurable_const.indicator hC).comp
        (hE.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
    have hK (C : Set ℝ) (hC : MeasurableSet C) : Measurable (K C) :=
      Measurable.lintegral_prod_right (hJ C hC)
    have hk : Measurable k :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable
    have hZeq (w : Ω) (hw : ∀ t, ContinuousWithinAt (Y w) (Ici t) t) :
        ∀ t, ContinuousWithinAt (Z w) (Ici t) t := by
      intro t
      have hmapping : MapsTo (fun u : NNReal => S w + u) (Ici t) (Ici (S w+t)) :=
        by
          intro a ha
          change t ≤ a at ha
          change S w+t ≤ S w+a
          exact add_le_add_right ha _
      exact ((hw (S w+t)).comp ((continuous_const.add continuous_id).continuousWithinAt) hmapping).sub
        continuousWithinAt_const
    have hZ : AEMeasurable Z Q := by
      let W (w : Ω) (u : NNReal) := E (Y w,S w+u) - E (Y w,S w)
      have hW : Measurable W := by
        apply measurable_pi_lambda
        intro u
        exact (hE.comp (hY.prodMk (hS.add measurable_const))).sub (hE.comp (hY.prodMk hS))
      refine hW.aemeasurable.congr ?_
      filter_upwards [ae_restrict_of_ae hr] with w hw
      funext u
      change E (Y w,S w+u) - E (Y w,S w) = Z w u
      rw [hEval (Y w) hw, hEval (Y w) hw]
    have hR (C : Set ℝ) (hC : MeasurableSet C) : M C = ∫⁻ f, K C f ∂P.map Y :=
      rateOneResolventAsMeasurablePathOccupationTestV1 P X hm hr M hM E hE hEval C hC
    have hR' : M B = ∫⁻ w, K B (Y w) ∂P := by
      rw [hR B hB,lintegral_map (hK B hB) hY]
    have hFactor (C : Set ℝ) (hC : MeasurableSet C) :
        (∫⁻ w, k (S w) * K C (Z w) ∂Q) = d * M C := by
      rw [hR C hC]
      exact separateFiniteTimeAndFutureWeightsFactorOfJointProductLawV1 Q (P.map Y) S Z
        hS.aemeasurable hZ hLaw k (K C) hk (hK C hC)
    have hTail (C : Set ℝ) (hC : MeasurableSet C) (w : Ω) :
        (∫⁻ t in Ici (S w:ℝ), J C (Z w) (t-(S w:ℝ)) ∂V) = k (S w)*K C (Z w) := by
      exact exponentialRateOneTailShiftFactorsDiscountV1 _ (S w).coe_nonneg _ ((hJ C hC).comp
        (measurable_const.prodMk measurable_id))
    have hshift (w : Ω) (t : ℝ) (ht : (S w:ℝ) ≤ t) :
        (t.toNNReal:NNReal) = S w+(t-(S w:ℝ)).toNNReal := by
      have h0 := (S w).coe_nonneg.trans ht
      apply NNReal.eq
      rw [NNReal.coe_add,Real.coe_toNNReal _ h0,Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
      ring
    have hKLower : ∀ᵐ w ∂Q, k (S w)*K L (Z w) ≤ K B (Y w) := by
      filter_upwards [ae_restrict_of_ae hr,hShiftLower] with w hw hlo
      rw [← hTail L hL w]
      refine le_trans (b := ∫⁻ t in Ici (S w:ℝ), J B (Y w) t ∂V) ?_
        (lintegral_mono' Measure.restrict_le_self le_rfl)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      change J L (Z w) (t-(S w:ℝ)) ≤ J B (Y w) t
      have hJ1 := hEval (Z w) (hZeq w hw) (t-(S w:ℝ)).toNNReal
      have hJ2 := hEval (Y w) hw t.toNNReal
      unfold J
      rw [hJ1,hJ2]
      change L.indicator (fun _ => 1) (Z w (t-(S w:ℝ)).toNNReal) ≤
        B.indicator (fun _ => 1) (X t.toNNReal w)
      rw [hshift w t ht]
      by_cases hmem : Z w (t-(S w:ℝ)).toNNReal ∈ L
      · rw [indicator_of_mem hmem,indicator_of_mem (hlo _ hmem)]
      · rw [indicator_of_notMem hmem]
        exact bot_le
    have hKUpper (hNoEarly : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) :
        ∀ᵐ w ∂Q, K B (Y w) ≤ k (S w)*K D (Z w) := by
      filter_upwards [ae_restrict_of_ae hr,ae_restrict_of_ae hNoEarly,hShiftUpper] with w hw hearly hup
      rw [← hTail D hD w,← lintegral_indicator measurableSet_Ici]
      apply lintegral_mono_ae
      filter_upwards [rateOneObservationTimeIsAlmostSurelyPositiveV1] with t ht
      have hJ2 := hEval (Y w) hw t.toNNReal
      change J B (Y w) t ≤ (Ici (S w:ℝ)).indicator (fun t => J D (Z w) (t-(S w:ℝ))) t
      simp only [J,hJ2,Y]
      by_cases hmB : X t.toNNReal w ∈ B
      · have htpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
        have he2 := (hearly _ htpos hmB).2
        have he3 : (S w:ℝ) ≤ t := by
          have he3' : (S w:ℝ) ≤ (t.toNNReal:ℝ) := by exact_mod_cast he2
          rwa [Real.coe_toNNReal _ ht.le] at he3' 
        rw [indicator_of_mem hmB,indicator_of_mem (show t ∈ Ici (S w:ℝ) from he3)]
        rw [hEval (Z w) (hZeq w hw)]
        have hx := hup (t-(S w:ℝ)).toNNReal (hshift w t he3 ▸ hmB)
        rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hmB]
        exact bot_le
    have hcut (hNoEarly : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) :
        ∫⁻ w, K B (Y w) ∂P = ∫⁻ w, K B (Y w) ∂Q := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr_ae
      filter_upwards [hr,hNoEarly] with w hw hearly
      by_cases hwa : w ∈ A
      · rw [indicator_of_mem hwa]
      · rw [indicator_of_notMem hwa]
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [rateOneObservationTimeIsAlmostSurelyPositiveV1] with t ht
        change J B (Y w) t = 0
        rw [show J B (Y w) t = B.indicator (fun _ => 1) (X t.toNNReal w) from by simp [J,hEval (Y w) hw,Y]]
        exact indicator_of_notMem (fun h => hwa ((hearly _ (Real.toNNReal_pos.mpr ht) h).1)) (fun _ => 1)
    change d * M L ≤ M B ∧
      ((∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) → M B ≤ d * M D)
    constructor
    · rw [← hFactor L hL,hR']
      exact (lintegral_mono_ae hKLower).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    · intro hNoEarly
      rw [← hFactor D hD,hR',hcut hNoEarly]
      exact lintegral_mono_ae (hKUpper hNoEarly)

  have positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
      {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (B : Set ℝ) (hB : IsClosed B)
      (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
      (∀ t : NNReal, 0 < t → X t w ∈ B →
        Kyprianou.Ch03.firstHittingTime X B w ≤ (t : WithTop NNReal)) ∧
      (∀ s : NNReal, Kyprianou.Ch03.firstHittingTime X B w = (s:WithTop NNReal) → X s w ∈ B) := by
    let S := {t : NNReal | 0 < t ∧ X t w ∈ B}
    have hS : BddBelow S := ⟨0,fun _ _ => zero_le⟩
    change (∀ t : NNReal, 0 < t → X t w ∈ B →
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) ≤ t) ∧ _
    refine ⟨?_,?_⟩
    · intro t ht htB
      exact sInf_le ⟨t,⟨ht,htB⟩,rfl⟩
    · intro t hn
      change sInf ((fun z : NNReal => (z : WithTop NNReal)) '' S) = t at hn
      have hne : S.Nonempty := by
        by_contra! he
        exact WithTop.coe_ne_top (by simpa only [he, image_empty, sInf_empty] using hn.symm)
      rw [← WithTop.coe_sInf' hne hS,WithTop.coe_inj] at hn
      have hcl : t ∈ closure S := hn ▸ csInf_mem_closure hne hS
      have hsub : S ⊆ Ici t := by
        intro u hu
        exact hn ▸ csInf_le hS hu
      have hc := ((hX t).mono hsub).mem_closure hcl (show MapsTo (fun u => X u w) S B from fun u hu => hu.2)
      rwa [hB.closure_eq] at hc

  have levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
      (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
      (hZero : ∀ᵐ w ∂P, X 0 w = 0)
      (hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (x : ℝ) (hx : x ≠ 0) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
      (hrM : Antitone r) (hrT : Tendsto r atTop (𝓝 0))
      (hStop : ∀ n, IsStoppingTime F (Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n)))) :
      ∀ᵐ w ∂P, Tendsto (fun n => Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n)) w)
        atTop (𝓝 (Kyprianou.Ch03.firstHittingTime X {x} w)) := by
    let T (n : ℕ) := Kyprianou.Ch03.firstHittingTime X (Icc (x-r n) (x+r n))
    let A := Kyprianou.Ch03.firstHittingTime X {x}
    let S (w : Ω) := ⨆ n, T n w
    let tS (w : Ω) : NNReal := (S w).untopD 0
    let tT (n : ℕ) (w : Ω) : NNReal := (T n w).untopD 0
    have htS (w : Ω) (hw : S w ≠ ⊤) : S w = (tS w : WithTop NNReal) := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
      simp only [tS,← hs,WithTop.untopD_coe]
    have htT (n : ℕ) (w : Ω) (hw : T n w ≠ ⊤) : T n w = (tT n w : WithTop NNReal) := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
      simp only [tT,← hs,WithTop.untopD_coe]
    have hmono (w : Ω) : Monotone (fun n => T n w) := by
      intro j n hj
      apply sInf_le_sInf
      rintro y ⟨u,⟨hu,hb⟩,rfl⟩
      have hb' : X u w ∈ Icc (x-r j) (x+r j) :=
        ⟨by linarith [hb.1, hrM hj], by linarith [hb.2,hrM hj]⟩
      exact ⟨u,⟨hu,hb'⟩,rfl⟩
    have hlim (w : Ω) : Tendsto (fun n => T n w) atTop (𝓝 (S w)) := tendsto_atTop_iSup (hmono w)
    have hSA (w : Ω) : S w ≤ A w := by
      apply iSup_le
      intro n
      apply sInf_le_sInf
      rintro y ⟨u,⟨hu,hb⟩,rfl⟩
      have he : X u w = x := mem_singleton_iff.mp hb
      have hm : X u w ∈ Icc (x-r n) (x+r n) := by rw [he]; exact ⟨by linarith [hr n],by linarith [hr n]⟩
      exact ⟨u,⟨hu,hm⟩,rfl⟩
    have hSStop : IsStoppingTime F S := by
      intro t
      have he : {w | S w ≤ (t:WithTop NNReal)} =
          ⋂ n, {w | T n w ≤ (t:WithTop NNReal)} := by
        apply Set.ext
        intro w
        simp only [mem_setOf_eq,mem_iInter,S]
        exact iSup_le_iff
      rw [he]
      exact MeasurableSet.iInter (fun n => hStop n t)
    have hqlc := (Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes P F X hX hF
      S T tS tT (fun w hw => htS w (bne_iff_ne.mp hw))
      (fun n w hw => htT n w (bne_iff_ne.mp hw)) hSStop hStop
      (Eventually.of_forall hmono) (Eventually.of_forall hlim)).1
    filter_upwards [hqlc,hRight,hZero] with w hq hw hz
    have he : A w = S w := by
      refine le_antisymm ?_ (hSA w)
      by_cases htop : S w = ⊤
      · simp [htop]
      · have hq' := hq (bne_iff_ne.mpr htop)
        have hcontact (n : ℕ) : X (tT n w) w ∈ Icc (x-r n) (x+r n) := by
          have hne : T n w ≠ ⊤ := ne_top_of_le_ne_top htop (le_iSup (fun j => T j w) n)
          exact (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
            X w _ isClosed_Icc hw).2 _ (htT n w hne)
        have hb (n : ℕ) : |X (tT n w) w - x| ≤ r n := by
          exact abs_le.mpr ⟨by linarith [(hcontact n).1],by linarith [(hcontact n).2]⟩
        have hba : Tendsto (fun n => |X (tT n w) w - x|) atTop (𝓝 |X (tS w) w - x|) :=
          (continuous_abs.tendsto _).comp (hq'.sub tendsto_const_nhds)
        have hbc : |X (tS w) w - x| ≤ 0 :=
          le_of_tendsto_of_tendsto hba hrT (Eventually.of_forall hb)
        have hContact : X (tS w) w = x := by
          exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbc (abs_nonneg _)))
        have hspos : 0 < tS w := by
          by_contra! hn
          have h0 : tS w = 0 := le_antisymm hn zero_le
          rw [h0,hz] at hContact
          exact hx hContact.symm
        rw [htS w htop]
        exact (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
          X w {x} isClosed_singleton hw).1 _ hspos (mem_singleton_iff.mpr hContact)
    change Tendsto (fun n => T n w) atTop (𝓝 (A w))
    rw [he]
    exact hlim w

  have extendedNonnegativeRateOneDiscountContinuousV1 :
      Continuous (fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal) : ℝ)))) := by
    classical
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    let g (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
    have hg : Continuous g := by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
    have hk (s : WithTop NNReal) (hs : s ≠ ⊤) : k s = g (s.untopD 0) := if_neg hs
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto k (𝓝 t) (𝓝 (k t))
    by_cases ht : t = ⊤
    · subst t
      rw [show k ⊤ = 0 from if_pos rfl]
      apply tendsto_order.mpr
      constructor
      · intro y hy
        exact (not_lt_zero hy).elim
      · intro y hy
        have hReal : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
          change Tendsto (ENNReal.ofReal ∘ fun x : ℝ => Real.exp (-x)) atTop (𝓝 0)
          simpa only [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
        obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp hReal).2 y hy)
        let c : NNReal := b.toNNReal
        filter_upwards [((WithTop.tendsto_nhds_top_iff (fun z : WithTop NNReal => z)).mp
          (tendsto_id (x := 𝓝 (⊤ : WithTop NNReal)))) c] with s hs
        by_cases htop : s = ⊤
        · simpa only [k,if_pos htop] using hy
        · rw [hk _ htop]
          obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
          have hc : c < u := WithTop.coe_lt_coe.mp (hu ▸ hs)
          have hcu : (c:ℝ) < (u:ℝ) := hc
          rw [← hu,WithTop.untopD_coe]
          exact hb _ ((Real.le_coe_toNNReal b).trans hcu.le)
    · rw [hk _ ht]
      have he : ∀ᶠ s in 𝓝 t, s ∈ ({⊤} : Set (WithTop NNReal))ᶜ :=
        isClosed_singleton.isOpen_compl.mem_nhds (by exact ht)
      have hl : Tendsto (g ∘ WithTop.untopD (0:NNReal)) (𝓝 t) (𝓝 (g (t.untopD 0))) :=
        (hg.tendsto (t.untopD 0)).comp (WithTop.tendsto_untopD (0:NNReal) ht)
      exact hl.congr' (he.mono (fun s hs => (hk _ hs).symm))

  have expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T : ℕ → Ω → WithTop NNReal) (U : Ω → WithTop NNReal)
      (hT : ∀ n, Measurable (T n))
      (hL : ∀ᵐ w ∂P, Tendsto (fun n => T n w) atTop (𝓝 (U w))) :
      let k := fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
      Tendsto (fun n => ∫⁻ w, k (T n w) ∂P) atTop (𝓝 (∫⁻ w, k (U w) ∂P)) := by
    dsimp only
    let k := fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
      else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    have hk : Continuous k := extendedNonnegativeRateOneDiscountContinuousV1
    apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1)
    · exact Eventually.of_forall (fun n => hk.measurable.comp (hT n))
    · exact Eventually.of_forall (fun n => Eventually.of_forall (fun w => by
        change k (T n w) ≤ 1
        by_cases ht : T n w = ⊤
        · simp [k,ht]
        · simpa only [k,if_neg ht,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _)))))
    · simp
    · exact hL.mono (fun w hw => (hk.tendsto _).comp hw)

  have stoppedTimeFutureJointLawOfCumulativeRectanglesV1
      {Y : Type} [MeasurableSpace Y] (U : Measure (NNReal × Y)) [IsFiniteMeasure U]
      (W : Measure Y) [IsFiniteMeasure W]
      (h : ∀ (t : NNReal) (B : Set Y), MeasurableSet B →
        U (Iic t ×ˢ B) = U (Iic t ×ˢ univ) * W B) :
      U = (U.map Prod.fst).prod W := by
    apply Measure.ext_prod
    intro A B hA hB
    let L := (U.restrict (Prod.snd ⁻¹' B)).map Prod.fst
    let R := W B • U.map Prod.fst
    have he (S : Set NNReal) (hS : MeasurableSet S) : L S = U (S ×ˢ B) := by
      rw [Measure.map_apply measurable_fst hS,Measure.restrict_apply (measurable_fst hS)]
      rfl
    have he' (S : Set NNReal) (hS : MeasurableSet S) : R S = U (S ×ˢ univ) * W B := by
      simp only [R, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hS]
      rw [mul_comm]
      congr 2
      ext p
      simp
    have hLR : L = R := by
      have hcover : ⋃ n : ℕ, Iic ((n:ℕ):NNReal) = univ := by
        apply iUnion_Iic_of_not_bddAbove_range
        rintro ⟨r,hr⟩
        obtain ⟨n,hn⟩ := exists_nat_gt r
        exact hn.not_ge (hr ⟨n,rfl⟩)
      refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun n : ℕ => Iic (n:NNReal))
        (by rw [← borel_eq_generateFrom_Iic NNReal]; exact BorelSpace.measurable_eq) isPiSystem_Iic hcover (fun n => ⟨(n:NNReal),rfl⟩)
        (fun n => measure_ne_top _ _) ?_
      rintro _ ⟨t,rfl⟩
      rw [he _ measurableSet_Iic,he' _ measurableSet_Iic]
      exact h _ _ hB
    calc
      _ = L A := (he _ hA).symm
      _ = R A := congrArg (fun m : Measure NNReal => m A) hLR
      _ = _ := by
        rw [he' _ hA,Measure.prod_prod, Measure.map_apply measurable_fst hA]
        congr 2
        ext p
        simp

  have strongMarkovJointFiniteTimeAndFuturePathLawV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
      (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
      (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
      (S : Ω → NNReal) (hS : Measurable S)
      (hSτ : ∀ w, τ w ≠ ⊤ → τ w = (S w : WithTop NNReal))
      (hShift : AEMeasurable (fun w u => X (S w + u) w - X (S w) w)
        (P.restrict {w | τ w ≠ ⊤}))
      (hOrig : Measurable (fun w u => X u w)) :
      (P.restrict {w | τ w ≠ ⊤}).map (fun w => (S w, fun u => X (S w+u) w-X (S w) w)) =
        ((P.restrict {w | τ w ≠ ⊤}).map S).prod (P.map (fun w u => X u w)) := by
    let Q := P.restrict {w | τ w ≠ ⊤}
    let Z (w : Ω) := fun u => X (S w+u) w-X (S w) w
    let W := P.map (fun w u => X u w)
    let U := Q.map (fun w => (S w,Z w))
    have hU : AEMeasurable (fun w => (S w,Z w)) Q := hS.aemeasurable.prodMk hShift
    letI : IsFiniteMeasure U := Measure.isFiniteMeasure_map Q _
    letI : IsFiniteMeasure W := Measure.isFiniteMeasure_map P _
    have hfin : MeasurableSet {w | τ w ≠ ⊤} := (hτ.measurableSet_eq_top).compl
    have hπ : U.map Prod.fst = Q.map S := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hU]
      rfl
    change U = (Q.map S).prod W
    rw [← hπ]
    apply stoppedTimeFutureJointLawOfCumulativeRectanglesV1
    intro t B hB
    let D := {w | τ w ≤ (t : WithTop NNReal)}
    let I : Ω → ℝ := D.indicator (fun _ => 1)
    have hD : MeasurableSet D := F.le t _ (hτ t)
    have hI : Measurable I := measurable_const.indicator hD
    have hI1 : I ⁻¹' {1} = D := by
      ext w
      by_cases hw : w ∈ D
      · simp [I,indicator_of_mem hw,hw]
      · simp [I,indicator_of_notMem hw,hw]
    have ha : ∀ s : NNReal, MeasurableSet[F s]
        (D ∩ {w | τ w ≤ (s : WithTop NNReal)}) := by
      intro s
      have he : D ∩ {w | τ w ≤ (s : WithTop NNReal)} =
          {w | τ w ≤ ((min t s : NNReal) : WithTop NNReal)} := by
        ext w
        simp only [D,mem_inter_iff,mem_setOf_eq,WithTop.coe_min,le_min_iff]
      rw [he]
      exact F.mono (min_le_right t s) _ (hτ (min t s))
    have hSM := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F X hX hF τ hτ S (fun w hw => hSτ w (bne_iff_ne.mp hw)) D ha
    rw [show {w : Ω | τ w != ⊤} = {w | τ w ≠ ⊤} from Set.ext (fun w => bne_iff_ne)] at hSM
    change Q.map (fun w => (I w,Z w)) = (Q.map I).prod W at hSM
    have hComp : ∀ᵐ w ∂Q, (S w ≤ t) ↔ w ∈ D := by
      filter_upwards [ae_restrict_mem hfin] with w hw
      change S w ≤ t ↔ τ w ≤ (t:WithTop NNReal)
      rw [hSτ w hw,WithTop.coe_le_coe]
    have hComp' (B' : Set (NNReal → ℝ)) (hB' : MeasurableSet B') :
        U (Iic t ×ˢ B') = Q (D ∩ Z ⁻¹' B') := by
      rw [show U = Q.map (fun w => (S w,Z w)) from rfl,
        Measure.map_apply_of_aemeasurable hU (measurableSet_Iic.prod hB')]
      apply measure_congr
      filter_upwards [hComp] with w hw
      apply propext
      change (S w ≤ t ∧ Z w ∈ B') ↔ (w ∈ D ∧ Z w ∈ B')
      exact and_congr_left' hw
    have hRect : Q (D ∩ Z ⁻¹' B) = Q D * W B := by
      have htest := congrArg (fun m : Measure (ℝ × (NNReal → ℝ)) => m ({1} ×ˢ B)) hSM
      rw [Measure.map_apply_of_aemeasurable (hI.aemeasurable.prodMk hShift)
          ((measurableSet_singleton 1).prod hB),
        Measure.prod_prod, Measure.map_apply hI (measurableSet_singleton 1), hI1] at htest
      convert htest using 2
      ext w
      change (w ∈ D ∧ Z w ∈ B) ↔ (I w = 1 ∧ Z w ∈ B)
      exact and_congr_left' (by rw [← hI1]; rfl)
    rw [hComp' B hB,hComp' univ MeasurableSet.univ,preimage_univ,inter_univ]
    exact hRect

  have delayedTranslatedOpenSetHasJointVersionV1
      {Ω : Type} [MeasurableSpace Ω] (X : NNReal → Ω → ℝ)
      (hm : ∀ t, Measurable (X t)) (d : NNReal) (O : Set ℝ) (hO : IsOpen O) :
      ∃ E : ℝ × Ω → WithTop NNReal, Measurable E ∧
        ∀ (x : ℝ) (w : Ω),
          (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) →
          E (x,w) = sInf {u : WithTop NNReal | ∃ t : NNReal,
            d ≤ t ∧ X t w - x ∈ O ∧ u = (t : WithTop NNReal)} := by
    classical
    let Q (q : ℚ) (z : ℝ × Ω) : WithTop NNReal :=
      if d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal z.2 - z.1 ∈ O then
        ((q:ℝ).toNNReal : WithTop NNReal) else ⊤
    have hQ (q : ℚ) : Measurable (Q q) := by
      by_cases hq : d ≤ (q:ℝ).toNNReal
      · simp only [Q,hq,true_and]
        have h : MeasurableSet {z : ℝ × Ω | X (q:ℝ).toNNReal z.2 - z.1 ∈ O} := by
          exact hO.measurableSet.preimage (((hm _).comp measurable_snd).sub measurable_fst)
        exact Measurable.ite h measurable_const measurable_const
      · simp only [Q,hq,false_and,if_false]
        exact measurable_const
    refine ⟨fun z => ⨅ q, Q q z,Measurable.iInf hQ,?_⟩
    intro x w hw
    let T : WithTop NNReal := ⨅ q, Q q (x,w)
    change T = sInf _
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      by_contra! hbad
      have hB : ∃ b : NNReal, t < b ∧ (b : WithTop NNReal) < T := by
        by_cases he : T = ⊤
        · exact ⟨t+1, by simp, by rw [he]; exact WithTop.coe_lt_top _⟩
        · lift T to NNReal using he with z hz
          obtain ⟨b,htb,hbz⟩ := exists_between (WithTop.coe_lt_coe.mp hbad)
          exact ⟨b,htb,WithTop.coe_lt_coe.mpr hbz⟩
      obtain ⟨b,htb,hbT⟩ := hB
      have hGood : ∀ᶠ u in nhdsWithin t (Ici t), X u w - x ∈ O :=
        ((hw t).sub continuousWithinAt_const).tendsto (hO.mem_nhds htx)
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hGood
      have htbr : (t : ℝ) < (b : ℝ) := by exact_mod_cast htb
      have hmid : (t : ℝ) < min ((t : ℝ) + δ) (b : ℝ) :=
        lt_min (by linarith) htbr
      obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn hmid
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hqt
      let u := Real.toNNReal (q : ℝ)
      have hu : (u : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos.le
      have hut : t < u := by exact_mod_cast (show (t : ℝ) < (u : ℝ) by rw [hu]; exact hqt)
      have hdist : dist u t < δ := by
        rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith [min_le_left ((t : ℝ)+δ) (b : ℝ)]
      have hux : X u w - x ∈ O := hBall ⟨hdist,hut.le⟩
      have hub : u < b := by
        exact_mod_cast (show (u : ℝ) < (b : ℝ) by rw [hu]; exact hqb.trans_le (min_le_right _ _))
      have hle : T ≤ (u : WithTop NNReal) := by
        calc
          T ≤ Q q (x,w) := iInf_le _ _
          _ = (u : WithTop NNReal) := by
            change (if d ≤ u ∧ X u w - x ∈ O then (u : WithTop NNReal) else ⊤) = _
            rw [if_pos ⟨ht.trans hut.le,hux⟩]
      exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hub).trans hbT)
    · apply le_iInf
      intro q
      by_cases hq : d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal w - x ∈ O
      · simp only [Q,hq,if_true]
        apply sInf_le
        exact ⟨_,hq.1,hq.2,rfl⟩
      · simp only [Q,hq,if_false]
        exact le_top



  have translatedThickeningMembershipV1 (K : Set ℝ) (x z d : ℝ) :
      z ∈ Metric.thickening d {y | y - x ∈ K} ↔ z - x ∈ Metric.thickening d K := by
    rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y-x,hy,by rwa [Real.dist_eq,show z-x-(y-x)=z-y by ring,← Real.dist_eq]⟩
    · rintro ⟨y,hy,hd⟩
      refine ⟨y+x,?_,?_⟩
      · change y+x-x ∈ K
        simpa using hy
      · rwa [Real.dist_eq,show z-(y+x)=z-x-y by ring,← Real.dist_eq]

  have translatedClosedHittingTimeHasJointMeasurableVersionV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ)
      (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
      (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
      (hFC : F.IsRightContinuous)
      (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (K : Set ℝ) (hK : IsClosed K) :
      ∃ T : ℝ × Ω → WithTop NNReal, Measurable T ∧ ∀ x,
        (fun w => T (x,w)) =ᵐ[P] Kyprianou.Ch03.firstHittingTime X {y | y-x ∈ K} := by
    have hJE := fun m n : ℕ => delayedTranslatedOpenSetHasJointVersionV1 X hm
      (1 / ((m : NNReal)+1)) (Metric.thickening (1/((n:ℝ)+1)) K) Metric.isOpen_thickening
    choose E hE hE' using hJE
    let T (z : ℝ × Ω) : WithTop NNReal := ⨅ m, ⨆ n, E m n z
    refine ⟨T,Measurable.iInf (fun m => Measurable.iSup (hE m)),?_⟩
    intro x
    have hk : IsClosed {y : ℝ | y-x ∈ K} := hK.preimage (continuous_id.sub continuous_const)
    have ha := Kyprianou.Ch03.closedHitDelayedApproxAEEqV1 P F X hX hF _ hk
      (fun j n => Kyprianou.Ch03.delayedOpenHitStoppingV1 P F X hX hF hFC
        (1 / ((j:NNReal)+1)) _ Metric.isOpen_thickening)
    filter_upwards [hr,ha] with w hwr hw
    rw [hw]
    unfold T
    congr with j
    congr with n
    rw [hE' j n x w hwr]
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,hz,rfl⟩
      exact ⟨t,⟨ht,(translatedThickeningMembershipV1 K x (X t w) _).mpr hz⟩,rfl⟩
    · rintro ⟨t,⟨ht,hz⟩,rfl⟩
      exact ⟨t,ht,(translatedThickeningMembershipV1 K x (X t w) _).mp hz,rfl⟩

  have unitResolventDiscountedEntranceTestsOnCompleteNormalizedSampleV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ)
      (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
      (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
      (h0 : ∀ᵐ w ∂P, X 0 w = 0)
      (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (M : Measure ℝ) [IsProbabilityMeasure M]
      (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
        ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1) :
      ∃ (h : ℝ → ℝ≥0∞) (G : ℕ → ℝ → ℝ≥0∞), Measurable h ∧
        (∀ x, (0 < h x) ↔ (0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})) ∧
        (∀ n, Measurable (G n)) ∧ (∀ n x, G n x ≤ 1) ∧
        (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (h x))) ∧
        (∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
          h x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r))) ∧
        (∀ n, ∀ᵐ x ∂volume, let r := ((2:ℝ)^(n+1))⁻¹
          M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r))) := by
    classical
    let τ (C : Set ℝ) := Kyprianou.Ch03.firstHittingTime X C
    let S (C : Set ℝ) (w : Ω) : NNReal := (τ C w).untopD 0
    let A (C : Set ℝ) := {w | τ C w ≠ ⊤}
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    have hk : Continuous k := extendedNonnegativeRateOneDiscountContinuousV1
    let d (C : Set ℝ) := ∫⁻ w, k (τ C w) ∂P
    have hk1 (t : WithTop NNReal) : k t ≤ 1 := by
      by_cases ht : t = ⊤
      · simp [k,ht]
      · simpa only [k, if_neg ht, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg (t.untopD 0))))
    let r (n : ℕ) : ℝ := ((2:ℝ)^(n+1))⁻¹
    let B (x a : ℝ) := Icc (x-a) (x+a)
    let h (x : ℝ) := d {x}
    let G (n : ℕ) (x : ℝ) := if x = 0 then h x else d (B x (r n))
    have hr₀ (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hsT (C : Set ℝ) (w : Ω) (hw : τ C w ≠ ⊤) : τ C w = (S C w : WithTop NNReal) := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
      simp only [S,← hs,WithTop.untopD_coe]
    have hsE (C : Set ℝ) (w : Ω) (hw : Kyprianou.Ch03.firstEntranceTime X C w ≠ ⊤) :
        Kyprianou.Ch03.firstEntranceTime X C w =
          (((Kyprianou.Ch03.firstEntranceTime X C w).untopD 0 : NNReal):WithTop NNReal) := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
      simp only [← hs,WithTop.untopD_coe]
    have hStop (C : Set ℝ) (hC : IsClosed C) : IsStoppingTime F (τ C) :=
      Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isClosed P F X hX hF C hC
        (fun w => (Kyprianou.Ch03.firstEntranceTime X C w).untopD 0) (S C)
        (fun w hw => hsE C w (bne_iff_ne.mp hw)) (fun w hw => hsT C w (bne_iff_ne.mp hw))
    have hA (C : Set ℝ) (hC : IsClosed C) : MeasurableSet (A C) :=
      (hStop C hC).measurableSet_eq_top.compl
    have hS (C : Set ℝ) (hC : IsClosed C) : Measurable (S C) := (hStop C hC).measurable'.untopD _
    have hR (C : Set ℝ) (hC : IsClosed C) (D L K : Set ℝ)
        (hD : MeasurableSet D) (hL : MeasurableSet L) (hK : MeasurableSet K)
        (hLo : ∀ᵐ w ∂P.restrict (A C), ∀ u,
          X (S C w+u) w-X (S C w) w ∈ L → X (S C w+u) w ∈ K)
        (hHi : ∀ᵐ w ∂P.restrict (A C), ∀ u,
          X (S C w+u) w ∈ K → X (S C w+u) w-X (S C w) w ∈ D) :
        d C * M L ≤ M K ∧
          ((∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ K → w ∈ A C ∧ S C w ≤ t) →
            M K ≤ d C * M D) := by
      obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
      let Z (w : Ω) (u : NNReal) := X (S C w+u) w-X (S C w) w
      let Y (w : Ω) (t : NNReal) := X t w
      have hmY : Measurable Y := measurable_pi_lambda _ hm
      let W (w : Ω) (u : NNReal) := E (Y w,S C w+u) - E (Y w,S C w)
      have hmW : Measurable W := by
        apply measurable_pi_lambda
        intro u
        exact (hE.comp (hmY.prodMk ((hS C hC).add measurable_const))).sub
          (hE.comp (hmY.prodMk (hS C hC)))
      have hZ : AEMeasurable Z (P.restrict (A C)) := by
        refine hmW.aemeasurable.congr ?_
        filter_upwards [ae_restrict_of_ae hr] with w hw
        funext u
        change E (Y w,S C w+u) - E (Y w,S C w) = Z w u
        rw [hEval (Y w) hw,hEval (Y w) hw]
      have hLaw := strongMarkovJointFiniteTimeAndFuturePathLawV1 P F X hX hF (τ C) (hStop C hC)
        (S C) (hS C hC) (hsT C) hZ hmY
      have hCeq : d C = ∫⁻ w, ENNReal.ofReal (Real.exp (-((S C w:NNReal):ℝ))) ∂P.restrict (A C) := by
        rw [← lintegral_indicator (hA C hC)]
        apply lintegral_congr
        intro w
        by_cases ht : τ C w = ⊤
        · rw [indicator_of_notMem (show w ∉ A C from fun h => h ht)]
          exact if_pos ht
        · rw [indicator_of_mem (show w ∈ A C from ht)]
          exact if_neg ht
      rw [hCeq]
      exact unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1 P X hm hr M hM
        (S C) (hS C hC) (A C) (hA C hC) hLaw K D L hK hD hL hLo hHi
    have hJ (K : Set ℝ) (hK : IsClosed K) :
        Measurable (fun x : ℝ => d {y | y-x ∈ K}) := by
      obtain ⟨T,hT,hEq⟩ := translatedClosedHittingTimeHasJointMeasurableVersionV1
        P F X hX hm hF hFC hr K hK
      have hTm : Measurable (fun x => ∫⁻ w, k (T (x,w)) ∂P) := Measurable.lintegral_prod_right
        (show Measurable (Function.uncurry (fun x w => k (T (x,w)))) from hk.measurable.comp hT)
      have he : (fun x => ∫⁻ w, k (T (x,w)) ∂P) = fun x => d {y | y-x ∈ K} := by
        funext x
        exact lintegral_congr_ae ((hEq x).fun_comp k)
      rwa [he] at hTm
    have hP0 (x : ℝ) : {y : ℝ | y-x ∈ ({0} : Set ℝ)} = {x} := by
      apply Set.ext
      intro y
      change y-x = 0 ↔ y = x
      exact sub_eq_zero
    have hPi (x a : ℝ) : {y : ℝ | y-x ∈ Icc (-a) a} = B x a := by
      apply Set.ext
      intro y
      change -a ≤ y-x ∧ y-x ≤ a ↔ x-a ≤ y ∧ y ≤ x+a
      constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
    have hhm : Measurable h := by simpa only [hP0,h] using hJ {0} isClosed_singleton
    refine ⟨h,G,hhm,?_,?_,?_,?_,?_,?_⟩
    · intro x
      have hmτ : Measurable (τ {x}) := (hStop {x} isClosed_singleton).measurable'
      have hk' (t : WithTop NNReal) : k t ≠ 0 ↔ t ≠ ⊤ := by
        by_cases ht : t = ⊤
        · simp [k,ht]
        · simp [k,ht,Real.exp_pos]
      have hhc : Function.support (fun w => k (τ {x} w)) =
          {w | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
        apply Set.ext
        intro w
        change k (τ {x} w) ≠ 0 ↔ _
        rw [hk',← lt_top_iff_ne_top]
        unfold τ Kyprianou.Ch03.firstHittingTime
        rw [sInf_lt_iff]
        constructor
        · rintro ⟨u,⟨t,ht,rfl⟩,_⟩
          exact ⟨t,ht.1,mem_singleton_iff.mp ht.2⟩
        · rintro ⟨t,ht,hEq⟩
          exact ⟨(t:WithTop NNReal),⟨t,⟨ht,mem_singleton_iff.mpr hEq⟩,rfl⟩,WithTop.coe_lt_top _⟩
      change 0 < (∫⁻ w, k (τ {x} w) ∂P) ↔ _
      have hkt : Measurable (fun w => k (τ {x} w)) := hk.measurable.comp hmτ
      rw [lintegral_pos_iff_support hkt,hhc]
    · intro n
      have hG : Measurable (fun x => d (B x (r n))) := by
        simpa only [hPi] using hJ (Icc (-(r n)) (r n)) isClosed_Icc
      exact Measurable.ite (measurableSet_singleton 0) hhm hG
    · intro n x
      have h' (C : Set ℝ) : d C ≤ 1 :=
        (lintegral_mono (fun w => hk1 (τ C w))).trans_eq (by simp)
      dsimp [G,h]
      split <;> exact h' _
    · intro x
      by_cases hx : x = 0
      · simpa only [G,if_pos hx] using tendsto_const_nhds
      · have hrA : Antitone r := by
          intro j n hj
          apply inv_anti₀ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj)
        have hrL : Tendsto r atTop (𝓝 0) := by
          apply tendsto_inv_atTop_zero.comp
          exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp (tendsto_add_atTop_nat 1)
        have hL := levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1 P F X hX hF
          h0 hr x hx r (fun n => (hr₀ n).le) hrA hrL (fun n => hStop _ isClosed_Icc)
        simpa only [G,if_neg hx,h,d,k,τ,B] using expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
          P (fun n => τ (B x (r n))) (τ {x}) (fun n => (hStop _ isClosed_Icc).measurable') hL
    · intro a ha
      apply Eventually.of_forall
      intro x
      have hlo : ∀ᵐ w ∂P.restrict (A {x}), ∀ u,
          X (S {x} w+u) w-X (S {x} w) w ∈ Icc (-a) a → X (S {x} w+u) w ∈ B x a := by
        filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem (hA {x} isClosed_singleton)] with w hw wa u hu
        have hcontact := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
          X w {x} isClosed_singleton hw).2 _ (hsT _ w wa)
        have he := mem_singleton_iff.mp hcontact
        exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
      exact (hR {x} isClosed_singleton univ (Icc (-a) a) (B x a)
        MeasurableSet.univ measurableSet_Icc measurableSet_Icc hlo (Eventually.of_forall (fun _ _ _ => trivial))).1
    · intro n
      have hA0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]
        have he : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
        rw [he]
        exact measure_singleton (μ := volume) (0:ℝ)
      filter_upwards [hA0] with x hx
      dsimp [G]
      rw [if_neg hx]
      let C := B x (r n)
      have hhi : ∀ᵐ w ∂P.restrict (A C), ∀ u,
          X (S C w+u) w ∈ C → X (S C w+u) w-X (S C w) w ∈ Icc (-(2*r n)) (2*r n) := by
        filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem (hA C isClosed_Icc)] with w hw wa u hu
        have hc := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
          X w C isClosed_Icc hw).2 _ (hsT C w wa)
        exact ⟨by linarith [hc.2,hu.1],by linarith [hc.1,hu.2]⟩
      have he : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ C → w ∈ A C ∧ S C w ≤ t := by
        filter_upwards [hr] with w hw t ht htC
        have hh := (positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
          X w C isClosed_Icc hw).1 t ht htC
        change τ C w ≤ (t:WithTop NNReal) at hh
        have he := ne_top_of_le_ne_top WithTop.coe_ne_top hh
        refine ⟨he,?_⟩
        rw [hsT C w he] at hh
        exact WithTop.coe_le_coe.mp hh
      exact (hR C isClosed_Icc (Icc (-(2*r n)) (2*r n)) ∅ C
        measurableSet_Icc MeasurableSet.empty measurableSet_Icc
        (Eventually.of_forall fun _ _ hz => hz.elim) hhi).2 he

  have realLevyProcessPullsBackAlongMeasurePreservingV1
      {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
      (P : Measure Omega) (Q : Measure E)
      (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
      (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
      IsRealLevyProcess Q (fun t z => X t (pi z)) := by
    obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
    have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
      rw [ae_iff] at hh ⊢
      obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
      apply measure_mono_null (preimage_mono hN)
      rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
    have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
      rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
    refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
    · intro s t
      have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
      change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
        Measure.map (X t ∘ pi) Q
      rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
      exact hS s t
    · intro n times htimes A hA
      let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
      have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
      have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
        rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
        exact MeasurableSet.iInter fun i => hD i (hA i)
      change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
        ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
      rw [hme _ hAll]
      simp_rw [hme _ (hD _ (hA _))]
      exact hI n times htimes A hA


  classical
  let Q := P.completion
  let Ωc := NullMeasurableSpace Ω P
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let pi : Ωc → Ω := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi Q = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess Q Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
  let Y (t : NNReal) (w : Ωc) := if t = 0 then 0 else Xc t w
  have hY : IsLevyProcess Y Q := Kyprianou.Ch06.Bridges.realLevySourceToPublished Q Xc hXc
  obtain ⟨F,hF,hRC,_⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation Q Xc hXc
  have he := Kyprianou.Ch06.Bridges.genericZeroNormalisation Q Xc hXc.2.1
  have hm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0 <;> simp [Y,ht,hXc.1 t]
  have hr : ∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    filter_upwards [hXc.2.2.2.2,he] with w hp hw t
    rw [show (fun u => Y u w) = (fun u => Xc u w) from funext hw]
    exact (hp t).1
  have hzero : ∀ᵐ w ∂Q, Y 0 w = 0 := Eventually.of_forall (by intro w; simp [Y])
  have hMY (B : Set ℝ) (hB : MeasurableSet B) :
      M B = ∫⁻ t : ℝ, Q {w | Y t.toNNReal w ∈ B} ∂expMeasure 1 := by
    rw [hM B hB]
    apply lintegral_congr
    intro t
    have hf : Q {w | Y t.toNNReal w ∈ B} = Q {w | Xc t.toNNReal w ∈ B} := by
      apply measure_congr
      filter_upwards [he] with w hw
      change (Y t.toNNReal w ∈ B) = (Xc t.toNNReal w ∈ B)
      rw [show Y t.toNNReal w = Xc t.toNNReal w from hw t.toNNReal]
    rw [hf]
    rfl
  obtain ⟨h,G,hh,hP,hG,h1,hlim,hlo,hhi⟩ :=
    unitResolventDiscountedEntranceTestsOnCompleteNormalizedSampleV1 Q F Y hY hm hF hRC hzero hr M hMY
  refine ⟨h,G,hh,?_,hG,h1,hlim,hlo,hhi⟩
  intro x
  rw [hP x]
  have hP' : {w : Ωc | ∃ t : NNReal, 0 < t ∧ Y t w = x} =
      {w : Ωc | ∃ t : NNReal, 0 < t ∧ Xc t w = x} := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨t,ht,hw⟩
      exact ⟨t,ht,by simpa only [Y,if_neg ht.ne'] using hw⟩
    · rintro ⟨t,ht,hw⟩
      exact ⟨t,ht,by simpa only [Y,if_neg ht.ne'] using hw⟩
  rw [hP']
  rfl
