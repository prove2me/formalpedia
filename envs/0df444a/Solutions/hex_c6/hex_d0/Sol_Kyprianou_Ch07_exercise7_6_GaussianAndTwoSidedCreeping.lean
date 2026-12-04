-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_6_GaussianAndTwoSidedCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:07:10.472812+00:00
-- url     : https://prove2.me/submissions/12019fb0-873f-4097-bec8-eb7ad8cc8e04

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2

open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem compoundPoissonHasZeroQuadraticCharacteristicSlopeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ) (σ : NNReal)
    (hX : IsRealLevyProcess P X) (hCP : IsCompoundPoissonProcess P X)
    (hψ : ∀ (t : NNReal) (θ : ℝ), (∫ w, Complex.exp (Complex.I*((θ*X t w:ℝ):ℂ)) ∂P) =
       Complex.exp (-((t:ℝ):ℂ)*ψ θ))
    (hLim : Tendsto (fun θ : ℝ => ψ θ / ((θ^2:ℝ):ℂ)) atTop (𝓝 (((σ:ℝ)/2:ℝ):ℂ))) :
    σ = 0 := by
  classical
  obtain ⟨r,hr⟩ : ∃ r : NNReal, ∀ t : NNReal,
      ENNReal.ofReal (Real.exp (-((r:ℝ)*(t:ℝ)))) ≤ P {w | X t w = 0} := by
    rcases hCP with h | ⟨r,N,Y,hr,hN,hY,hPo,hRep,_⟩
    · refine ⟨0,?_⟩
      intro t
      have hh : P {w | X t w = 0} = 1 := by
        rw [← measure_univ (μ := P)]
        apply measure_congr
        filter_upwards [h] with w hw
        change (X t w = 0) = (w ∈ (univ : Set Ω))
        simp [hw t]
      simp [hh]
    · refine ⟨r,?_⟩
      intro t
      have h0 := hPo t 0
      have hsub : {w | N t w = 0} ≤ᵐ[P] {w | X t w = 0} := by
        filter_upwards [hRep] with w hw hw0
        change N t w = 0 at hw0
        change X t w = 0
        rw [hw t, hw0,Finset.range_zero,Finset.sum_empty]
      have hm := measure_mono_ae hsub
      rw [h0,poissonMeasure_singleton] at hm
      simpa [NNReal.coe_mul] using hm
  let T (θ : ℝ) : NNReal := ⟨(θ^2)⁻¹, inv_nonneg.mpr (sq_nonneg θ)⟩
  let G (θ : ℝ) (w : Ω) : ℂ := Complex.exp (Complex.I*((θ*X (T θ) w:ℝ):ℂ))
  let H (θ : ℝ) : ℂ := ∫ w, G θ w ∂P
  have hpow : Tendsto (fun θ : ℝ => θ^2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨max 1 b,?_⟩
    intro a ha
    have h1 := (le_max_left 1 b).trans ha
    have hb := (le_max_right 1 b).trans ha
    nlinarith
  have hT : Tendsto (fun θ : ℝ => (T θ:ℝ)) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hpow
  have hBn (θ : ℝ) (w : Ω) : ‖G θ w‖ = 1 := by
    dsimp [G]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hcf (θ : ℝ) : ‖H θ-1‖ ≤ 2*(1-Real.exp (-((r:ℝ)*(T θ:ℝ)))) := by
    let A : Set Ω := {w | X (T θ) w ≠ 0}
    have hAm : MeasurableSet A := (measurableSet_eq_fun (hX.1 _) measurable_const).compl
    have hg : Measurable (G θ) := by
      dsimp [G]
      exact (((Complex.continuous_ofReal.measurable.comp ((hX.1 _).const_mul _)).const_mul _).cexp)
    have hInt : Integrable (G θ) P := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall (fun w => by rw [hBn]))
    have hDiff : Integrable (fun w => G θ w - 1) P := hInt.sub (integrable_const _)
    have hBound : ∀ w, ‖G θ w-1‖ ≤ A.indicator (fun _ => (2:ℝ)) w := by
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw]
        calc
          _ ≤ ‖G θ w‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
          _ = 2 := by norm_num [hBn]
      · have hz : X (T θ) w = 0 := by
          by_contra! h; exact hw h
        simp [Set.indicator_of_notMem hw,G,hz]
    have hp : Real.exp (-((r:ℝ)*(T θ:ℝ))) ≤ P.real {w | X (T θ) w = 0} := by
      have he := ENNReal.toReal_mono (measure_ne_top P _) (hr (T θ))
      simpa [Measure.real,Real.exp_nonneg] using he
    have hmc : P.real A = 1-P.real {w | X (T θ) w = 0} := by
      have hset : A = {w | X (T θ) w = 0}ᶜ := rfl
      have hs : MeasurableSet {w | X (T θ) w = 0} :=
        measurableSet_eq_fun (hX.1 _) measurable_const
      rw [hset,measureReal_compl hs]
      simp
    calc
      ‖H θ-1‖ = ‖∫ w, G θ w-1 ∂P‖ := by rw [integral_sub hInt (integrable_const _)]; simp [H]
      _ ≤ ∫ w, ‖G θ w-1‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ w, A.indicator (fun _ => (2:ℝ)) w ∂P :=
        integral_mono hDiff.norm ((integrable_const _).indicator hAm) hBound
      _ = P.real A * 2 := by
        rw [integral_indicator hAm,integral_const]
        simp [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      _ ≤ 2*(1-Real.exp (-((r:ℝ)*(T θ:ℝ)))) := by rw [hmc]; linarith
  have hBoundT : Tendsto (fun θ : ℝ => 2*(1-Real.exp (-((r:ℝ)*(T θ:ℝ))))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun θ : ℝ => -((r:ℝ)*(T θ:ℝ))) atTop (𝓝 0) := by
      simpa using (hT.const_mul (r:ℝ)).neg
    have ht := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).const_mul (2:ℝ)
  have hOne : Tendsto H atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    exact squeeze_zero (fun θ => norm_nonneg _) hcf hBoundT
  have hLimit := (hLim.neg.cexp)
  have hForm (θ : ℝ) : Complex.exp (-(ψ θ / ((θ^2:ℝ):ℂ))) = H θ := by
    rw [show H θ = Complex.exp (-((T θ:ℝ):ℂ)*ψ θ) from hψ (T θ) θ]
    change _ = Complex.exp (-(((θ^2)⁻¹:ℝ):ℂ)*ψ θ)
    rw [Complex.ofReal_inv]
    congr 1
    ring
  have h := tendsto_nhds_unique (hLimit.congr hForm) hOne
  have heq := congrArg norm h
  simp [Complex.norm_exp] at heq
  exact heq

private theorem compoundPoissonReflectedLawV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : NNReal → Ω → ℝ)
    (h : IsCompoundPoissonProcess P X) :
    IsCompoundPoissonProcess P (fun t w => -X t w) := by
  rcases h with h | ⟨r,N,Y,hr,hN,hY,hPo,hRep,hEq,hInd,hStat,hIncr,hMix⟩
  · left
    filter_upwards [h] with w hw t
    simp [hw t]
  · right
    refine ⟨r,N,fun i w => -Y i w,hr,hN,fun i => (hY i).neg,hPo,?_,?_,?_,hStat,hIncr,?_⟩
    · filter_upwards [hRep] with w hw t
      rw [hw t,Finset.sum_neg_distrib]
    · intro i j
      let neg : ℝ → ℝ := fun x => -x
      change P.map (neg ∘ Y i) = P.map (neg ∘ Y j)
      rw [← Measure.map_map measurable_neg (hY i),← Measure.map_map measurable_neg (hY j),hEq i j]
    · intro n A hA
      let B (i : Fin n) : Set ℝ := (fun x : ℝ => -x) ⁻¹' A i
      exact hInd n B (fun i => measurable_neg (hA i))
    · intro k m times counts A hA
      let B (i : Fin m) : Set ℝ := (fun x : ℝ => -x) ⁻¹' A i
      exact hMix k m times counts B (fun i => measurable_neg (hA i))

private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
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

private theorem bochnerIntegralPreservedByCompletionV1
    {Omega E : Type} [m : MeasurableSpace Omega]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (P : Measure Omega) (f : Omega → E) :
    (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
  classical
  let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : P.completion.trim hle = P := by
    apply @Measure.ext Omega m
    intro B hB
    exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
  by_cases h : AEStronglyMeasurable f P
  · have h' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr h
    exact (integral_trim_ae hle h').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  · have hc : ¬ AEStronglyMeasurable (fun w : NullMeasurableSpace Omega P => f w) P.completion := by
      intro he
      have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) := by
        exact he.stronglyMeasurable_mk.measurable.congr_ae he.ae_eq_mk.symm
      have hn : NullMeasurable f P := fun B hB => hm hB
      exact h hn.aemeasurable.aestronglyMeasurable
    rw [integral_undef (fun hw => hc hw.aestronglyMeasurable),
      integral_undef (fun hw => h hw.aestronglyMeasurable)]


private theorem positivePartPoissonIncrementsForceMonotoneCountsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : NNReal → Ω → ℕ) (hn : ∀ t : NNReal, Measurable (N t))
    (r : NNReal)
    (hPo : ∀ (t : NNReal) (n : ℕ), P {w | N t w = n} = poissonMeasure (r*t) {n})
    (hIncr : ∀ (s t : NNReal) (n : ℕ), P {w | N (s+t) w - N s w = n} = poissonMeasure (r*t) {n}) :
    ∀ᵐ w ∂P, Monotone (fun q : ℚ≥0 => N (q:NNReal) w) := by
  have hM (Z : Ω → ℕ) (hz : Measurable Z) (q : NNReal)
      (hLaw : ∀ n : ℕ, P {w | Z w = n} = poissonMeasure q {n}) :
      (∫⁻ w, (Z w:ENNReal) ∂P) = (q:ENNReal) := by
    rw [← lintegral_map (f := fun n : Nat => (n:ENNReal)) (measurable_of_countable _) hz]
    rw [lintegral_countable']
    let ν := poissonMeasure q
    have hm (n : ℕ) : P.map Z {n} = ν {n} := by
      rw [Measure.map_apply hz (measurableSet_singleton n)]
      exact hLaw n
    simp_rw [hm]
    have hs := poissonExpectation_hasSum q
    have he (n : ℕ) : (n:ENNReal) * ν {n} = ENNReal.ofReal ((n:ℝ)*ν.real {n}) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable,hs.tsum_eq]
    simp
  have hLt (s t : NNReal) : ∀ᵐ w ∂P, N s w ≤ N (s+t) w := by
    let Z (w : Ω) := N (s+t) w - N s w
    let W (w : Ω) := N s w - N (s+t) w
    have hZ : Measurable Z := (hn _).sub (hn _)
    have hW : Measurable W := (hn _).sub (hn _)
    have hEq (w : Ω) : (N (s+t) w:ENNReal) + W w = (N s w:ENNReal)+Z w := by
      norm_cast
      dsimp [Z,W]
      omega
    have he : (∫⁻ w, (N (s+t) w:ENNReal) ∂P) + (∫⁻ w, (W w:ENNReal) ∂P) =
        (∫⁻ w, (N s w:ENNReal) ∂P) + (∫⁻ w, (Z w:ENNReal) ∂P) := by
      have htM (u : NNReal) : Measurable (fun w => (N u w : ENNReal)) :=
        (measurable_of_countable (fun n : ℕ => (n:ENNReal))).comp (hn u)
      rw [← lintegral_add_left (htM (s+t)), ← lintegral_add_left (htM s)]
      exact lintegral_congr hEq
    rw [hM _ (hn _) _ (hPo _),hM _ (hn _) _ (hPo _),hM Z hZ _ (hIncr s t)] at he
    have he' : (∫⁻ w, (W w:ENNReal) ∂P) = 0 := by
      rw [mul_add,ENNReal.coe_add] at he
      have hfinite : ((r*s:NNReal):ENNReal)+((r*t:NNReal):ENNReal) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩
      exact (ENNReal.add_right_inj hfinite).mp (he.trans (add_zero _).symm)
    have hzero := (lintegral_eq_zero_iff ((measurable_of_countable (fun n : ℕ => (n:ENNReal))).comp hW)).mp he'
    filter_upwards [hzero] with w hw
    change (W w : ENNReal) = 0 at hw
    exact Nat.sub_eq_zero_iff_le.mp (by exact_mod_cast hw)
  have hAll : ∀ᵐ w ∂P, ∀ q a : ℚ≥0, (q ≤ a) → N (q:NNReal) w ≤ N (a:NNReal) w := by
    refine ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun a => ?_))
    by_cases hqa : q ≤ a
    · have hc : (q:NNReal) ≤ (a:NNReal) := by exact_mod_cast hqa
      filter_upwards [hLt (q:NNReal) ((a:NNReal)-(q:NNReal))] with w hw _
      rwa [add_tsub_cancel_of_le hc] at hw
    · exact Eventually.of_forall (fun w h => (hqa h).elim)
  exact hAll.mono (fun w hw q a hqa => hw q a hqa)

private theorem compoundPoissonOpenUpperEntranceIsIrregularV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (hCP : IsCompoundPoissonProcess P X) :
    IsIrregularFor P X 0 (Ioi 0) := by
  classical
  suffices hz : ∀ᵐ w ∂P, ∃ δ : ℚ≥0, 0 < δ ∧
      ∀ q : ℚ≥0, q < δ → X (q:NNReal) w = 0 by
    unfold IsIrregularFor
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hz,hX.2.2.2.2] with w hw hpath
    apply propext
    change firstEntranceTime X 0 (Ioi 0) w = 0 ↔ False
    constructor
    · intro he
      obtain ⟨δ,hδ,hN⟩ := hw
      have hδN : 0 < (δ:NNReal) := by exact_mod_cast hδ
      obtain ⟨t,ht,htd,htx⟩ :=
        ((Kyprianou.Ch06.entranceZeroAndPositivePersistence P X (Ioi 0)).1 w).mp he _ hδN
      have hv : ∀ᶠ u in 𝓝[Ici t] t, 0 < X u w :=
        (hpath t).1.tendsto (eventually_gt_nhds htx)
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hv
      have hh : (t:ℝ) < min ((t:ℝ)+ε) (δ:ℝ) := lt_min (by linarith) (by exact_mod_cast htd)
      obtain ⟨a,ha,hb⟩ := exists_rat_btwn hh
      have ha0 : 0 < (a:ℝ) := (NNReal.coe_nonneg _).trans_lt ha
      let q : ℚ≥0 := ⟨a,by exact_mod_cast ha0.le⟩
      have hqd : q < δ := by exact_mod_cast (hb.trans_le (min_le_right _ _))
      have hqt : t ≤ (q:NNReal) := by exact_mod_cast ha.le
      have hdist : dist (q:NNReal) t < ε := by
        rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hqt))]
        change (a:ℝ)-(t:ℝ) < ε
        linarith [hb.trans_le (min_le_left _ _)]
      exact (ne_of_gt (hsub ⟨hdist,hqt⟩)) (hN q hqd)
    · exact False.elim
  rcases hCP with hZ | ⟨r,N,Y,hRate,hNm,hY,hPo,hRep,hEq,hInd,hIncr,_⟩
  · filter_upwards [hZ] with w hw
    exact ⟨1,zero_lt_one,fun q _ => hw q⟩
  have hMon := positivePartPoissonIncrementsForceMonotoneCountsV1 P N hNm r hPo hIncr
  let B : Set Ω := {w | ∀ q : ℚ≥0, 0 < q → N (q:NNReal) w ≠ 0}
  let q (n : ℕ) : ℚ≥0 := (1/2)^n
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hL : Tendsto (fun n => ((q n:NNReal):ℝ)) atTop (𝓝 0) := by
    simpa [q] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2<1))
  have hB (n : ℕ) : P B ≤ 1-ENNReal.ofReal (Real.exp (-((r:ℝ)*((q n:NNReal):ℝ)))) := by
    have hs : MeasurableSet {w | N (q n:NNReal) w = 0} := measurableSet_eq_fun (hNm _) measurable_const
    have hm : P B ≤ P {w | N (q n:NNReal) w = 0}ᶜ :=
      measure_mono (show B ⊆ {w | N (q n:NNReal) w = 0}ᶜ from fun w hw => hw _ (hq n))
    rw [measure_compl hs (measure_ne_top P _),measure_univ,hPo _ 0,poissonMeasure_singleton] at hm
    simpa [NNReal.coe_mul] using hm
  have hEL : Tendsto (fun n => ENNReal.ofReal (Real.exp (-((r:ℝ)*((q n:NNReal):ℝ))))) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => -((r:ℝ)*((q n:NNReal):ℝ))) atTop (𝓝 0) := by simpa using (hL.const_mul (r:ℝ)).neg
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto 0).comp ht)
  have hLim : Tendsto (fun n => 1-ENNReal.ofReal (Real.exp (-((r:ℝ)*((q n:NNReal):ℝ))))) atTop (𝓝 0) := by
    have hk : Tendsto (fun _ : ℕ => (1:ENNReal)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using ENNReal.Tendsto.sub hk hEL (Or.inl (by simp))
  have hb : P B = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := P B)) hLim hB
  have hf : ∀ᵐ w ∂P, w ∉ B := by
    apply ae_iff.mpr
    simpa only [not_not, Set.setOf_mem_eq] using hb
  filter_upwards [hMon,hf,hRep] with w hm hw hr
  have he : ∃ δ : ℚ≥0, 0 < δ ∧ N (δ:NNReal) w = 0 := by
    by_contra! hn
    apply hw
    intro q hq
    exact hn q hq
  obtain ⟨δ,hδ,hN⟩ := he
  refine ⟨δ,hδ,?_⟩
  intro q hq
  have hn : N (q:NNReal) w = 0 := le_antisymm ((hm hq.le).trans_eq hN) bot_le
  rw [hr _,hn,Finset.range_zero,Finset.sum_empty]

private theorem measurablePositiveGermOfRightContinuousPathsV1 :
    ∃ B : Set (NNReal → ℝ), MeasurableSet B ∧
      ∀ p : NNReal → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        (p ∈ B ↔ ∀ d : NNReal, 0 < d → ∃ t : NNReal, 0 < t ∧ t < d ∧ 0 < p t) := by
  let qs : Set ℚ≥0 := Ioi 0
  let G (d : ℚ≥0) : Set (NNReal → ℝ) :=
    ⋃ q : ℚ≥0, if 0 < q ∧ q < d then {f | 0 < f (q:NNReal)} else ∅
  let B := ⋂ d : qs, G d.1
  have hMeas : MeasurableSet B := by
    apply MeasurableSet.iInter
    intro d
    apply MeasurableSet.iUnion
    intro q
    split_ifs
    · exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · exact MeasurableSet.empty
  refine ⟨B,hMeas,?_⟩
  intro p hp
  constructor
  · intro he d hd
    have hdr : (0:ℝ) < d := by exact_mod_cast hd
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hdr
    let q : ℚ≥0 := ⟨r,by exact_mod_cast hr.le⟩
    have hq : 0 < q := by exact_mod_cast hr
    have hqd : (q:NNReal) < d := by exact_mod_cast hr'
    have H := (mem_iInter.mp he) (⟨q,hq⟩ : qs)
    obtain ⟨a,ha⟩ := mem_iUnion.mp H
    change p ∈ (if 0<a ∧ a<q then {f : NNReal → ℝ | 0<f (a:NNReal)} else ∅) at ha
    split_ifs at ha with h
    · exact ⟨a,by exact_mod_cast h.1,(by exact_mod_cast h.2 : (a:NNReal) < (q:NNReal)).trans hqd,ha⟩
    · exact False.elim ha
  · intro H
    apply mem_iInter.mpr
    intro d
    have hd : (0:NNReal) < (d.1:NNReal) := by exact_mod_cast d.2
    obtain ⟨t,ht,htd,hpt⟩ := H (d.1:NNReal) hd
    have he := (hp t).tendsto (eventually_gt_nhds hpt)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    have htdr : (t:ℝ) < (d.1:ℝ) := by exact_mod_cast htd
    have hbetween : (t:ℝ) < min ((t:ℝ)+ε) (d.1:ℝ) := lt_min (by linarith) htdr
    obtain ⟨r,htr,hr⟩ := exists_rat_btwn hbetween
    have hr0 : 0 < (r:ℝ) := (NNReal.coe_nonneg _).trans_lt htr
    let a : ℚ≥0 := ⟨r,by exact_mod_cast hr0.le⟩
    have ha0 : 0 < a := by exact_mod_cast hr0
    have had : a < d.1 := by exact_mod_cast (hr.trans_le (min_le_right _ _))
    have hat : t ≤ (a:NNReal) := by exact_mod_cast htr.le
    have hdist : dist (a:NNReal) t < ε := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hat))]
      change (r:ℝ)-(t:ℝ)<ε
      linarith [hr.trans_le (min_le_left _ _)]
    have hpa : 0 < p (a:NNReal) := hsub ⟨hdist,hat⟩
    apply mem_iUnion.mpr
    exact ⟨a,by simp [ha0,had,hpa]⟩

private theorem openUpperIrregularExcludesCreepingAtStrictNaturalStopV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ioi 0))
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F)
    (x : ℝ) (hx : 0 < x)
    (hτ : IsStoppingTime F (strictUpcrossing (fun t w => if t = 0 then 0 else X t w)
      (fun _ => ⊤) x)) :
    creepingProbability P X (fun _ => ⊤) x = 0 := by
  classical
  let Y (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  have hEq := Bridges.genericZeroNormalisation P X hX.2.1
  let τ := strictUpcrossing Y (fun _ => ⊤) x
  let T (w : Ω) := (τ w).untopD 0
  have hTm : Measurable T := (WithTop.measurable_untopD 0).comp (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
  let V (w : Ω) (u : NNReal) := Y (T w+u) w-Y (T w) w
  let Z (w : Ω) (u : NNReal) := Y u w
  have hYm (u : NNReal) : Measurable (Y u) := by
    by_cases hu : u = 0 <;> simp [Y,hu,hX.1 u]
  have hZm : Measurable Z := measurable_pi_lambda _ hYm
  obtain ⟨E,hEm,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hYmrc : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2,hEq] with w hc he t
    have hp : (fun u => Y u w) = fun u => X u w := funext he
    rw [hp]
    exact (hc t).1
  have hVm : AEMeasurable V P := by
    let V' (w : Ω) (u : NNReal) := E (Z w,T w+u)-E (Z w,T w)
    have hm : Measurable V' := by
      apply measurable_pi_lambda
      intro u
      exact (hEm.comp (hZm.prodMk (hTm.add measurable_const))).sub
        (hEm.comp (hZm.prodMk hTm))
    refine hm.aemeasurable.congr ?_
    filter_upwards [hYmrc] with w hw
    funext u
    simp [V',V,Z,hEval _ hw]
  let Q := P.restrict {w | τ w ≠ ⊤}
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F Y hY hNatural τ hτ T
    (fun w hw => by
      have hn : τ w ≠ ⊤ := by simpa using hw
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
      dsimp [T]
      rw [← hv]
      rfl) univ
    (fun s => MeasurableSet.univ.inter (hτ.measurableSet_le s))
  simp only [bne_iff_ne, Set.indicator_univ] at hLaw
  change Measure.map (fun w => ((1:ℝ),V w)) Q =
    (Measure.map (fun _ : Ω => (1:ℝ)) Q).prod (Measure.map Z P) at hLaw
  obtain ⟨B,hB,hBg⟩ := measurablePositiveGermOfRightContinuousPathsV1
  have hZzero : P (Z ⁻¹' B) = 0 := by
    apply measure_mono_null_ae _ hirr
    filter_upwards [hYmrc,hEq] with w hw he hBmem
    apply (Kyprianou.Ch06.entranceZeroAndPositivePersistence P X (Ioi 0)).1 w |>.mpr
    intro d hd
    obtain ⟨u,hu,hud,hval⟩ := (hBg (Z w) hw).mp hBmem d hd
    change ∀ t, Y t w = X t w at he
    have hval' : 0 < Y u w := hval
    rw [he u] at hval'
    exact ⟨u,hu,hud,hval'⟩
  have hRect := congrArg (fun M : Measure (ℝ × (NNReal → ℝ)) => M (univ ×ˢ B)) hLaw
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk (hVm.mono_measure Measure.restrict_le_self)) (MeasurableSet.univ.prod hB),
    Measure.prod_prod, Measure.map_apply hZm hB,hZzero,mul_zero] at hRect
  have hQzero : Q (V ⁻¹' B) = 0 := by
    convert hRect using 1
    congr 1
    ext w
    simp
  have hMeas : NullMeasurableSet (V ⁻¹' B) Q :=
    (hVm.mono_measure Measure.restrict_le_self).nullMeasurable hB
  have hFin : MeasurableSet {w | τ w ≠ ⊤} :=
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton ⊤).compl
  have hOut : ∀ᵐ w ∂P, τ w ≠ ⊤ → V w ∉ B := by
    have hz : ∀ᵐ w ∂Q, V w ∉ B := by
      apply ae_iff.mpr
      simpa only [not_not] using (show Q {w | V w ∈ B} = 0 from hQzero)
    exact (ae_restrict_iff' hFin).mp hz
  suffices h : P {w | PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0} = 0 by simp [creepingProbability,h]
  have hnull : ∀ᵐ w ∂P, ¬ (PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0) := by
    filter_upwards [hOut,hEq,hYmrc] with w hout he hR
    rintro ⟨hf,hz⟩
    change ∀ t, Y t w = X t w at he
    have hSame : strictUpcrossing X (fun _ => ⊤) x w = τ w := by
      simp only [τ,strictUpcrossing,he]
    change strictUpcrossing X (fun _ => ⊤) x w ≠ ⊤ at hf
    rw [hSame] at hf
    have hval : Y (T w) w = x := by
      change X ((strictUpcrossing X (fun _ => ⊤) x w).untopD 0) w - x = 0 at hz
      rw [hSame, sub_eq_zero] at hz
      rw [he]
      exact hz
    apply hout hf
    have hVrc (r : NNReal) : ContinuousWithinAt (V w) (Ici r) r := by
      let shift (u : NNReal) := T w+u
      have hShift : ContinuousWithinAt shift (Ici r) r :=
        (continuous_const.add continuous_id).continuousWithinAt
      have hMaps : MapsTo shift (Ici r) (Ici (shift r)) :=
        fun u hu => by simpa only [shift,mem_Ici,add_comm] using add_le_add_left hu (T w)
      have hc : ContinuousWithinAt (fun u : NNReal => Y (shift u) w) (Ici r) r :=
        (hR (shift r)).comp hShift hMaps
      exact hc.sub continuousWithinAt_const
    apply (hBg (V w) hVrc).mpr
    intro d hd
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    have ht' : T w = t := by
      change (τ w).untopD 0 = t
      rw [← ht,WithTop.untopD_coe]
    let C : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
      {r | 0 < r ∧ (r : WithTop NNReal) < ⊤ ∧ x < Y r w}
    have htC : sInf C = (t : WithTop NNReal) := ht.symm
    have hh : sInf C < ((t+d : NNReal) : WithTop NNReal) := by
      rw [htC]
      exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ hd)
    obtain ⟨_,⟨u,⟨hu0,huTop,huX⟩,rfl⟩,hu⟩ := sInf_lt_iff.mp hh
    have hut : t ≤ u := by
      apply WithTop.coe_le_coe.mp
      rw [← htC]
      exact sInf_le ⟨u,⟨hu0,huTop,huX⟩,rfl⟩
    have hut' : t < u := by
      refine lt_of_le_of_ne hut ?_
      intro heq
      rw [← heq,← ht',hval] at huX
      exact (lt_irrefl _ huX)
    refine ⟨u-t,tsub_pos_of_lt hut', (tsub_lt_iff_left hut).2 (WithTop.coe_lt_coe.mp hu),?_⟩
    rw [show V w (u-t) = Y (t + (u-t)) w - Y (T w) w by simp only [V,ht']]
    rw [add_comm t,tsub_add_cancel_of_le hut,hval]
    exact sub_pos.mpr huX
  simpa only [not_not] using ae_iff.mp hnull

private theorem openUpperIrregularExcludesCreepingAnySpaceV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hIrr : IsIrregularFor P X 0 (Ioi 0)) :
    creepingProbability P X (fun _ => ⊤) 1 = 0 := by
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let Ωc := NullMeasurableSpace Omega P
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess P.completion Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hIc : IsIrregularFor P.completion Xc 0 (Ioi 0) := hIrr
  let Y (t : NNReal) (w : Ωc) := if t = 0 then 0 else Xc t w
  have hY : IsLevyProcess Y P.completion := Bridges.realLevySourceToPublished P.completion Xc hXc
  have hYm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0 <;> simp [Y,ht,hXc.1 t]
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P.completion Y hYm
  let e (w : Ωc) := (Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w).untopD 0
  let H (w : Ωc) := (Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w).untopD 0
  have hE (w : Ωc) (hw : Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w ≠ ⊤) :
      Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w = (e w : WithTop NNReal) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [e,← ht,WithTop.untopD_coe]
  have hH (w : Ωc) (hw : Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w ≠ ⊤) :
      Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w = (H w : WithTop NNReal) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [H,← ht,WithTop.untopD_coe]
  have hStop := Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime P.completion F Y hY hF
    (Ioi (1:ℝ)) (Or.inl isOpen_Ioi) e H
    (fun w hw => hE w (by simpa using hw)) (fun w hw => hH w (by simpa using hw))
  have ht : Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) = strictUpcrossing Y (fun _ => ⊤) 1 := by
    funext w
    simp only [Kyprianou.Ch03.firstHittingTime,strictUpcrossing,WithTop.coe_lt_top,true_and,mem_Ioi]
  rw [ht] at hStop
  have hz : creepingProbability P.completion Xc (fun _ => ⊤) 1 = 0 :=
    openUpperIrregularExcludesCreepingAtStrictNaturalStopV1 P.completion Xc hXc hIc F hF 1 zero_lt_one hStop
  exact hz

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    let upCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) 1
    let downCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P (fun t omega => -X t omega)
          (fun _ => (⊤ : WithTop NNReal)) 1
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    (Tendsto (fun theta : Real =>
         Psi theta / ((theta ^ 2 : Real) : Complex))
         (Filter.comap (fun theta : Real => |theta|) atTop)
         (nhds (((sigma2 : Real) / 2 : Real) : Complex)) ∧
       ((upCreeps ∧ downCreeps) ↔ 0 < sigma2)) := by
  dsimp only
  have hHF := gaussianHighFrequencyCoefficientOfRealTripletV1 P X b sigma2 Pi Psi hTriplet hPsi
  refine ⟨hHF,?_⟩
  classical
  let Q := P.completion
  let Ωc := NullMeasurableSpace Omega P
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi Q = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  let Y (t : NNReal) (w : Omega) := -X t w
  let Yc (t : NNReal) (w : Ωc) := -Xc t w
  have hXc : IsRealLevyProcess Q Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
  have hY : IsRealLevyProcess P Y := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hYc : IsRealLevyProcess Q Yc := Kyprianou.Ch07.realLevyProcessNegation Q Xc hXc
  have hψQ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I*((θ*Xc t w:ℝ):ℂ)) ∂Q) =
      Complex.exp (-((t:ℝ):ℂ)*Psi θ) :=
    (bochnerIntegralPreservedByCompletionV1 P
      (fun w => Complex.exp (Complex.I*((θ*X t w:ℝ):ℂ)))).trans (hPsi t θ)
  have hLim : Tendsto (fun θ : ℝ => Psi θ / ((θ^2:ℝ):ℂ)) atTop (𝓝 (((sigma2:ℝ)/2:ℝ):ℂ)) := by
    have h : Tendsto (fun θ : ℝ => |θ|) atTop atTop := tendsto_atTop_atTop.mpr
      fun a => ⟨a,fun x hx => hx.trans (le_abs_self x)⟩
    have hi : Tendsto (fun θ : ℝ => θ) atTop (comap (fun θ : ℝ => |θ|) atTop) :=
      tendsto_comap_iff.mpr h
    exact hHF.comp hi
  have hYtrip := (realLevyTripletReflectedV1 P X b sigma2 Pi hTriplet).1
  have hEntranceLE {W : Type} (Z : NNReal → W → ℝ) (w : W) :
      firstEntranceTime Z 0 (Ici 0) w ≤ firstEntranceTime Z 0 (Ioi 0) w := by
    unfold firstEntranceTime
    apply sInf_le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht.1,Ioi_subset_Ici_self ht.2⟩,rfl⟩
  have hClosed (Z : NNReal → Omega → ℝ) (hO : IsRegularFor P Z 0 (Ioi 0)) :
      IsRegularFor P Z 0 (Ici 0) := by
    unfold IsRegularFor at hO ⊢
    apply le_antisymm (prob_le_one) ?_
    rw [← hO]
    apply measure_mono
    intro w hw
    change firstEntranceTime Z 0 (Ioi 0) w = 0 at hw
    change firstEntranceTime Z 0 (Ici 0) w = 0
    apply le_antisymm _ (show (0 : WithTop NNReal) ≤ _ from bot_le)
    exact hw ▸ hEntranceLE Z w
  have hCreepReg (Z : NNReal → Ωc → ℝ) (hZ : IsRealLevyProcess Q Z)
      (hc : 0 < creepingProbability Q Z (fun _ => ⊤) 1) :
      IsRegularFor Q Z 0 (Ici 0) := by
    rcases Kyprianou.Ch06.Bridges.closedPositiveEntranceRegularOrIrregularV2 Q Z hZ with hh|hh
    · exact hh
    · have hI : IsIrregularFor Q Z 0 (Ioi 0) := by
        unfold IsIrregularFor at hh ⊢
        apply measure_mono_null _ hh
        intro w hw
        change firstEntranceTime Z 0 (Ioi 0) w = 0 at hw
        change firstEntranceTime Z 0 (Ici 0) w = 0
        apply le_antisymm _ (show (0:WithTop NNReal) ≤ _ from bot_le)
        exact hw ▸ hEntranceLE Z w
      rw [openUpperIrregularExcludesCreepingAnySpaceV1 Q Z hZ hI] at hc
      exact (lt_irrefl _ hc).elim
  have hCreepNC (Z : NNReal → Ωc → ℝ) (hZ : IsRealLevyProcess Q Z)
      (hc : 0 < creepingProbability Q Z (fun _ => ⊤) 1) :
      ¬ IsCompoundPoissonProcess Q Z := by
    intro hh
    have hI := compoundPoissonOpenUpperEntranceIsIrregularV1 Q Z hZ hh
    rw [openUpperIrregularExcludesCreepingAnySpaceV1 Q Z hZ hI] at hc
    exact lt_irrefl _ hc
  constructor
  · rintro ⟨hU,hD⟩
    change 0 < creepingProbability Q Xc (fun _ => ⊤) 1 at hU
    change 0 < creepingProbability Q Yc (fun _ => ⊤) 1 at hD
    exact (gaussianTwoSidedCreepingForBothRegularLaddersV1 Q Xc Psi sigma2 hXc
      (hCreepNC Xc hXc hU) (hCreepNC Yc hYc hD)
      (hCreepReg Xc hXc hU) (hCreepReg Yc hYc hD) hψQ hLim).mp ⟨hU,hD⟩
  · intro hσ
    have hNCP : ¬ IsCompoundPoissonProcess P X := fun hc =>
      hσ.ne' (compoundPoissonHasZeroQuadraticCharacteristicSlopeV1 P X Psi sigma2 hX hc hPsi hLim)
    have hNCQ : ¬ IsCompoundPoissonProcess Q Xc := fun hc =>
      hσ.ne' (compoundPoissonHasZeroQuadraticCharacteristicSlopeV1 Q Xc Psi sigma2 hXc hc hψQ hLim)
    have hNCy : ¬ IsCompoundPoissonProcess P Y := by
      intro hc
      apply hNCP
      simpa only [Y,neg_neg] using compoundPoissonReflectedLawV1 P Y hc
    have hNCyc : ¬ IsCompoundPoissonProcess Q Yc := by
      intro hc
      apply hNCQ
      simpa only [Yc,neg_neg] using compoundPoissonReflectedLawV1 Q Yc hc
    have hO (Z : NNReal → Omega → ℝ) (e : ℝ) (ν : Measure ℝ)
        (hZ : IsRealLevyProcess P Z) (hNon : ¬ IsCompoundPoissonProcess P Z)
        (htrip : IsLevyKhintchineTriplet P Z e sigma2 ν) : IsRegularFor P Z 0 (Ioi 0) := by
      let d := e - ∫ x in {x : ℝ | |x| < 1}, x ∂ν
      have h := Kyprianou.Ch06.positiveHalfLineRegularityClassification P Z e d sigma2 ν hZ htrip
        (fun _ => rfl) hNon
      exact h.1.mpr (h.2.mpr (Or.inl (fun v => hσ.ne' v.1)))
    have hRc : IsRegularFor Q Xc 0 (Ici 0) := hClosed X (hO X b Pi hX hNCP hTriplet)
    have hDc : IsRegularFor Q Yc 0 (Ici 0) := hClosed Y (hO Y (-b) _ hY hNCy hYtrip)
    exact (gaussianTwoSidedCreepingForBothRegularLaddersV1 Q Xc Psi sigma2
      hXc hNCQ hNCyc hRc hDc hψQ hLim).mpr hσ
