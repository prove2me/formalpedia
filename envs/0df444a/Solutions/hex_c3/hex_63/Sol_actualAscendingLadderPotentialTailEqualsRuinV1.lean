-- Prove2me | solution 1 for actualAscendingLadderPotentialTailEqualsRuinV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:19:21.947821+00:00
-- url     : https://prove2.me/submissions/461ab330-4f16-4805-9eda-499d8e6d6560

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
import Theorems.hex_0f.hex_25.Thm_independentExponentialProductClockDiscountedOccupationV1
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_09.hex_ca.Thm_Kyprianou_Ch06_expClockSupremumActualLadderRatio
import Theorems.hex_0c.hex_ca.Thm_admissibleLocalTimePullsBackAlongIndependentProductV1
import Theorems.hex_24.hex_73.Thm_realLevyProcessPullsBackAlongIndependentProductV1
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (q : ℝ)
    (hX : IsRealLevyProcess P X)
    (hDriftsDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
    (hLocalTime : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hSurv : ∀ r : NNReal,
      (∫ w, if inverseLocalTime Lup r w = ⊤ then (0:ℝ) else 1 ∂P) =
        Real.exp (-(r : ℝ) * q))
    (hq : 0 < q) :
    ∃ U : Measure ℝ, IsFiniteMeasure U ∧
      (∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ r : ℝ in Ici 0,
        P {w | let tau := inverseLocalTime Lup r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B} ∂volume) ∧
      (∀ x : ℝ, 0 ≤ x → P {omega | Kyprianou.Ch05.PassageFinite
         X (fun _ => (⊤ : WithTop NNReal)) x omega} =
           ENNReal.ofReal (q) * U (Ioi x)) := by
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

  have actualLadderRealExponentAndPotentialV1
      {Omega : Type} [m : MeasurableSpace Omega]
      (P : Measure Omega) [IsProbabilityMeasure P]
      (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
      (L : NNReal → Omega → NNReal)
      (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L) :
      ∃ (k : ℝ → ℝ → ℝ) (U : Measure (NNReal × ℝ)),
        (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k a b) ∧
        (∀ b : ℝ, 0 ≤ b → ContinuousWithinAt (fun a => k a b) (Ici 0) 0) ∧
        (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
          (∫ w, let t := inverseLocalTime L r w
            if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
              b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*k a b)) ∧
        (∀ B : Set (NNReal × ℝ), MeasurableSet B →
          U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
            t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume) ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          (∫⁻ z, ENNReal.ofReal (Real.exp (-a*(z.1:ℝ)-b*z.2)) ∂U) = (ENNReal.ofReal (k a b))⁻¹ := by
    classical
    obtain ⟨κ,hκ,hCont,_⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X L hX hLocal
    let k (a b : ℝ) := (κ (↑a : ℂ) (↑b : ℂ)).re
    have hLm (t : NNReal) : Measurable (L t) := (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
    have hMono := hLocal.2.2.2.1.mono (fun _ hw => hw.2.1)
    letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
    let pi : NullMeasurableSpace Omega P → Omega := fun w => w
    have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
    have hmap : Measure.map pi P.completion = P := by
      ext B hB
      rw [Measure.map_apply hpi hB]
      rfl
    let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
    let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
    have hX' : IsRealLevyProcess P.completion X' :=
      realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
    have hLm' (t : NNReal) : Measurable (L' t) := (hLm t).comp hpi
    have hMono' : ∀ᵐ w ∂P.completion, Monotone (fun r => L' r w) := hMono
    obtain ⟨U,hU⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1
      P.completion X' L' hX' hLm' hMono'
    have hUI (B : Set (NNReal × ℝ)) (hB : MeasurableSet B) :
        U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
          t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume := hU B hB
    have hReal := actualLadderPotentialRealLaplaceOnAnySpaceV1 P X L U hX hLm hMono hUI κ hκ
    refine ⟨k,U,fun a b ha hb => (hReal a b ha hb).2.1,?_,?_,hUI,?_⟩
    · intro b hb
      let f (a : ℝ) : ℂ × ℂ := ((↑a : ℂ),(↑b : ℂ))
      have hF : ContinuousWithinAt f (Ici 0) 0 :=
        (Complex.continuous_ofReal.prodMk continuous_const).continuousWithinAt
      have hMap : MapsTo f (Ici 0) {ab : ℂ × ℂ | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} := by
        intro a ha
        exact ⟨by simpa [f] using ha,by simpa [f] using hb⟩
      have h := hCont (f 0) (hMap (mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)))
      have h' := h.comp hF hMap
      exact Complex.continuous_re.continuousAt.comp_continuousWithinAt h'
    · intro a b ha hb r
      have hh := hκ (↑a : ℂ) (↑b : ℂ) (by simpa using ha) (by simpa using hb) r
      have hRe := (hReal a b ha hb).1
      let f (w : Omega) :=
        let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X (t.untopD 0) w)
      have he : (∫ w, (↑(f w) : ℂ) ∂P) =
        ∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Complex.exp (-( (↑a:ℂ) * (↑((t.untopD 0 : NNReal):ℝ):ℂ) +
              (↑b:ℂ) * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with w
        unfold f
        dsimp only
        split_ifs with h
        · simp
        · rw [Complex.ofReal_exp]
          push_cast
          congr 1
          ring
      rw [hh,integral_complex_ofReal,hRe] at he
      have he' : (↑(∫ w, f w ∂P) : ℂ) = ↑(Real.exp (-(r:ℝ)*k a b)) := by
        rw [Complex.ofReal_exp]
        push_cast
        exact he
      exact Complex.ofReal_injective he'
    · intro a b ha hb
      have he := (hReal a b ha hb).2.2
      let c : NNReal × ℝ → ℝ × ℝ := fun z => ((z.1:ℝ),z.2)
      have hc : Measurable c :=
        (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
      let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1-b*z.2))
      have hf : Measurable f := by dsimp only [f]; fun_prop
      change (∫⁻ z, f z ∂(U.map c)) = _ at he
      rw [lintegral_map hf hc] at he
      exact he

  have commonIndependentScaledExponentialClockV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] :
      ∃ (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
        let Q := P.prod mu
        let e (a : ℝ) (z : Omega × NNReal) := z.2 / a.toNNReal
        (∀ᵐ z ∂Q, 0 < z.2) ∧
        (∀ a : ℝ, Measurable (e a)) ∧
        (∀ a : ℝ, 0 < a → ∀ t : NNReal,
          Q {z | t < e a z} = ENNReal.ofReal (Real.exp (-a*(t:ℝ)))) ∧
        (∀ (a : ℝ) (A : Set Omega) (B : Set NNReal),
          MeasurableSet A → MeasurableSet B →
          Q {z | z.1 ∈ A ∧ e a z ∈ B} = P A * Q {z | e a z ∈ B}) := by
    letI : MeasurableSpace Unit := ⊤
    let P₀ := Measure.dirac ()
    letI : IsProbabilityMeasure P₀ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
    obtain ⟨Q₀,hQ₀,_,he,_,_⟩ := independentExponentialProductClockDiscountedOccupationV1
      P₀ 1 zero_lt_one
    letI : IsProbabilityMeasure Q₀ := hQ₀
    let mu := Measure.map Prod.snd Q₀
    letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    let Q := P.prod mu
    have he₀ (t : NNReal) : mu (Ioi t) = ENNReal.ofReal (Real.exp (-(t:ℝ))) := by
      rw [show mu = Measure.map Prod.snd Q₀ from rfl,Measure.map_apply measurable_snd measurableSet_Ioi]
      change Q₀ {z : Unit × NNReal | t < z.2} = _
      simpa only [neg_mul,one_mul] using he t
    refine ⟨mu,inferInstance,?_,?_,?_,?_⟩
    · apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const measurable_snd)).2
      have hEq : {z : Omega × NNReal | 0 < z.2} = (univ : Set Omega) ×ˢ Ioi 0 := by ext z; simp
      change Q {z : Omega × NNReal | 0 < z.2} = 1
      rw [hEq,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,one_mul,he₀]
      simp
    · intro a
      exact measurable_snd.div_const a.toNNReal
    · intro a ha t
      have ha0 : 0 < a.toNNReal := Real.toNNReal_pos.mpr ha
      have hEq : {z : Omega × NNReal | t < z.2 / a.toNNReal} =
          (univ : Set Omega) ×ˢ Ioi (t*a.toNNReal) := by
        ext z
        simp [lt_div_iff₀ ha0]
      change Q {z : Omega × NNReal | t < z.2 / a.toNNReal} = _
      rw [hEq,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,one_mul,he₀]
      push_cast
      rw [Real.coe_toNNReal a ha.le]
      congr 2
      ring
    · intro a A B hA hB
      let D : Set NNReal := {u | u/a.toNNReal ∈ B}
      have hEq : {z : Omega × NNReal | z.1 ∈ A ∧ z.2/a.toNNReal ∈ B} = A ×ˢ D := rfl
      have hEq' : {z : Omega × NNReal | z.2/a.toNNReal ∈ B} = (univ : Set Omega) ×ˢ D := by
        ext z; simp [D]
      change Q {z : Omega × NNReal | z.1 ∈ A ∧ z.2/a.toNNReal ∈ B} =
        P A * Q {z : Omega × NNReal | z.2/a.toNNReal ∈ B}
      rw [hEq,hEq',show Q = P.prod mu from rfl,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]


  have oneSidedLadderRatioIdentifiesDiscountedMaximumLawV1
      (mu : Measure ℝ) [IsFiniteMeasure mu] (U : Measure (ℝ × ℝ))
      (hPos : ∀ᵐ y ∂mu, 0 ≤ y) (a : ℝ) (k : ℝ → ℝ)
      (hK0 : 0 < k 0)
      (hU : ∀ b : ℝ, 0 ≤ b →
        (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
          (ENNReal.ofReal (k b))⁻¹)
      (hRatio : ∀ b : ℝ, 0 ≤ b →
        k b * (∫ y, Real.exp (-b*y) ∂mu) = k 0) :
      mu = ENNReal.ofReal (k 0) •
        (Measure.map Prod.snd (U.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1))))) := by
    classical
    let f (b y : ℝ) := Real.exp (-b*y)
    let d (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1))
    have hd : Measurable d := by dsimp only [d]; fun_prop
    have hf (b : ℝ) : Measurable (f b) := by dsimp only [f]; fun_prop
    have hF (b : ℝ) (hb : 0 ≤ b) : Integrable (f b) mu := by
      apply (integrable_const (1:ℝ)).mono' (hf b).aestronglyMeasurable
      filter_upwards [hPos] with y hy
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hy)
    have hNonneg (b : ℝ) : 0 ≤ ∫ y, f b y ∂mu :=
      integral_nonneg (fun y => Real.exp_nonneg _)
    have hK (b : ℝ) (hb : 0 ≤ b) : 0 < k b := by
      by_contra! hn
      have hh := mul_nonpos_of_nonpos_of_nonneg hn (hNonneg b)
      have hr := hRatio b hb
      change k b*(∫ y, f b y ∂mu)=k 0 at hr
      exact (not_le_of_gt hK0) (hr ▸ hh)
    let nu : Measure ℝ := ENNReal.ofReal (k 0) • Measure.map Prod.snd (U.withDensity d)
    have hL (b : ℝ) (hb : 0 ≤ b) : (∫⁻ y, ENNReal.ofReal (f b y) ∂mu) =
        ENNReal.ofReal (k 0) * (ENNReal.ofReal (k b))⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hF b hb) (Eventually.of_forall (fun _ => Real.exp_nonneg _))]
      have he : (∫ y, f b y ∂mu) = k 0 / k b := by
        apply (eq_div_iff (ne_of_gt (hK b hb))).mpr
        rw [mul_comm]
        exact hRatio b hb
      rw [he,ENNReal.ofReal_div_of_pos (hK b hb),div_eq_mul_inv]
    have hR (b : ℝ) (hb : 0 ≤ b) : (∫⁻ y, ENNReal.ofReal (f b y) ∂nu) =
        ENNReal.ofReal (k 0) * (ENNReal.ofReal (k b))⁻¹ := by
      have hf' : Measurable (fun y => ENNReal.ofReal (f b y)) := (hf b).ennreal_ofReal
      unfold nu
      rw [lintegral_smul_measure,lintegral_map hf' measurable_snd]
      have hfc : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (f b z.2)) := hf'.comp measurable_snd
      rw [lintegral_withDensity_eq_lintegral_mul _ hd hfc,smul_eq_mul,← hU b hb]
      congr 1
      apply lintegral_congr
      intro z
      simp only [d,f,Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      ring
    change mu = nu
    apply Kyprianou.Ch05.measureEqOfFinitePositiveLaplace
    · intro b hb
      change (∫⁻ y, ENNReal.ofReal (f b y) ∂mu) < ⊤
      rw [← ofReal_integral_eq_lintegral_ofReal (hF b hb.le) (Eventually.of_forall (fun _ => Real.exp_nonneg _))]
      exact ENNReal.ofReal_lt_top
    · intro b hb
      change (∫⁻ y, ENNReal.ofReal (f b y) ∂mu) = ∫⁻ y, ENNReal.ofReal (f b y) ∂nu
      rw [hL b hb.le,hR b hb.le]


  have scaledExponentialMaximumHasActualLadderRatioV1
      {Omega : Type} [MeasurableSpace Omega]
      (P : Measure Omega) [IsProbabilityMeasure P]
      (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega) (L : NNReal → Omega → NNReal)
      (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
      (hNC : ∀ (mu : Measure NNReal) [IsProbabilityMeasure mu],
        ¬ IsSubordinatorProcess (P.prod mu) (fun t z => X t z.1))
      (k : ℝ → ℝ → ℝ)
      (hk : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
            b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*k a b))
      (U : Measure (ℝ × ℝ))
      (hUL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) = (ENNReal.ofReal (k a b))⁻¹) :
      ∃ (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
        let Q := P.prod mu
        let E (a : ℝ) (z : Omega × NNReal) := z.2/a.toNNReal
        let M (a : ℝ) (z : Omega × NNReal) := runningMaximum X (E a z) z.1
        (∀ᵐ z ∂Q, 0 < z.2) ∧
        (∀ a : ℝ, AEMeasurable (M a) Q ∧ (∀ᵐ z ∂Q, 0 ≤ M a z)) ∧
        (∀ a : ℝ, 0 < a →
          0 < k a 0 ∧ Q.map (M a) = ENNReal.ofReal (k a 0) •
            (Measure.map Prod.snd (U.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))))) := by
    classical
    obtain ⟨mu,hmu,hPositive,he,heLaw,hInd⟩ := commonIndependentScaledExponentialClockV1 P
    letI : IsProbabilityMeasure mu := hmu
    let Q := P.prod mu
    let E (a : ℝ) (z : Omega × NNReal) := z.2/a.toNNReal
    let M (a : ℝ) (z : Omega × NNReal) := runningMaximum X (E a z) z.1
    let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
    let L' (t : NNReal) (z : Omega × NNReal) := L t z.1
    let F' (t : NNReal) := (F t).comap (Prod.fst : Omega × NNReal → Omega)
    have hX' : IsRealLevyProcess Q X' := realLevyProcessPullsBackAlongIndependentProductV1 P mu X hX
    have hL' : IsAdmissibleLocalTimeAtMaximum Q F' X' L' :=
      admissibleLocalTimePullsBackAlongIndependentProductV1 P mu 0 F X L hL
    have hk' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : NNReal) :
        (∫ z, let t := inverseLocalTime L' r z
          if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
            b*runningMaximum X' (t.untopD 0) z) ∂Q) = Real.exp (-(r:ℝ)*k a b) := by
      let g (w : Omega) := let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
            b*runningMaximum X (t.untopD 0) w)
      change (∫ z, g z.1 ∂(P.prod mu)) = _
      rw [integral_fun_fst]
      simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,g] using hk a b ha hb r
    have hInd' (a : ℝ) (_ : 0 < a) (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set ℝ) (B : Set NNReal)
        (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
        Q {z | E a z ∈ B ∧ ∀ i, X' (times i) z ∈ A i} =
          Q {z | E a z ∈ B} * Q {z | ∀ i, X' (times i) z ∈ A i} := by
      let D : Set Omega := {w | ∀ i, X (times i) w ∈ A i}
      have hD : MeasurableSet D := by
        change MeasurableSet {w | ∀ i, X (times i) w ∈ A i}
        rw [show {w | ∀ i, X (times i) w ∈ A i} = ⋂ i, (X (times i)) ⁻¹' A i from by ext w; simp]
        exact MeasurableSet.iInter (fun i => hX.1 _ (hA i))
      have hDprod : {z : Omega × NNReal | ∀ i, X' (times i) z ∈ A i} = D ×ˢ (univ : Set NNReal) := by
        ext z; simp [D,X']
      rw [hDprod,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,mul_one,mul_comm]
      have hh := hInd a D B hD hB
      have hs : {z : Omega × NNReal | z.1 ∈ D ∧ E a z ∈ B} =
          {z | E a z ∈ B ∧ ∀ i, X' (times i) z ∈ A i} := by
        ext z
        exact and_comm
      rw [hs] at hh
      exact hh
    have hM (a : ℝ) : AEMeasurable (M a) Q :=
      Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 Q X' hX' (E a) (he a).aemeasurable
    have hMpos (a : ℝ) : ∀ᵐ z ∂Q, 0 ≤ M a z := by
      filter_upwards [hX'.2.1,hX'.2.2.2.2] with w hz hw
      let t := E a w
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X' u w) (fun u => (hw u).1) (fun u => by
          rcases (hw u).2 with h | h
          · subst u; exact ⟨X' 0 w,by simp⟩
          · exact h) t
      have hBound : BddAbove ((fun u => X' u w) '' Icc 0 t) :=
        ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
      change 0 ≤ runningMaximum X' t w
      rw [← hz]
      exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hR := Kyprianou.Ch06.expClockSupremumActualLadderRatio Q X' E hX'
      (fun a _ => he a) heLaw hInd' (hNC mu) L' F' k hL' hk'
    refine ⟨mu,hmu,hPositive,fun a => ⟨hM a,hMpos a⟩,?_⟩
    intro a ha
    obtain ⟨hK,hRatio⟩ := hR a ha
    let nu := Q.map (M a)
    have hp : ∀ᵐ y ∂nu, 0 ≤ y := by
      rw [ae_iff]
      have hs : MeasurableSet {y : ℝ | ¬ 0 ≤ y} := (measurableSet_le measurable_const measurable_id).compl
      rw [show nu = Q.map (M a) from rfl,Measure.map_apply_of_aemeasurable (hM a) hs]
      exact ae_iff.mp (hMpos a)
    letI : IsFiniteMeasure nu := ⟨by
      rw [show nu = Q.map (M a) from rfl,Measure.map_apply_of_aemeasurable (hM a) MeasurableSet.univ]
      exact measure_lt_top Q _⟩
    refine ⟨hK,?_⟩
    apply oneSidedLadderRatioIdentifiesDiscountedMaximumLawV1 nu U hp a (k a) hK (fun b hb => hUL a b ha.le hb)
    intro b hb
    have hMeas : Measurable (fun y : ℝ => Real.exp (-b*y)) := by fun_prop
    rw [show nu = Q.map (M a) from rfl,integral_map (hM a) hMeas.aestronglyMeasurable]
    exact hRatio b hb

  have probabilitiesOfAEIncreasingEventsConvergeV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
      (A : Nat → Set Omega) (B : Set Omega)
      (hA : ∀ n, NullMeasurableSet (A n) P)
      (hGood : ∀ᵐ w ∂P,
        (∀ n m : Nat, n ≤ m → w ∈ A n → w ∈ A m) ∧
        (w ∈ B ↔ ∃ n : Nat, w ∈ A n)) :
      Tendsto (fun n => P (A n)) atTop (𝓝 (P B)) := by
    classical
    obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hGood)
    let C (n : Nat) : Set (NullMeasurableSpace Omega P) := (A n) \ N
    have hn : ∀ᵐ w ∂P, w ∉ N := by
      rw [ae_iff]
      simpa using hNz
    have hC (n : Nat) : MeasurableSet (C n) := (hA n).diff hNm.nullMeasurableSet
    have hm : Monotone C := by
      intro n m hnm w hw
      have hg : (∀ n m : Nat, n ≤ m → w ∈ A n → w ∈ A m) ∧
          (w ∈ B ↔ ∃ n : Nat, w ∈ A n) := by
        exact Classical.byContradiction (fun h => hw.2 (hN h))
      exact ⟨hg.1 n m hnm hw.1,hw.2⟩
    have hPC (n : Nat) : P.completion (C n) = P (A n) := by
      change P ((A n) \ N) = P (A n)
      apply measure_congr
      filter_upwards [hn] with w hw
      change (w ∈ A n ∧ w ∉ N) = (w ∈ A n)
      simp [hw]
    have hUnion : P.completion (⋃ n, C n) = P B := by
      change P (⋃ n, C n) = P B
      apply measure_congr
      filter_upwards [hGood,hn] with w hw hw₀
      apply propext
      change w ∈ (⋃ n, C n) ↔ w ∈ B
      rw [hw.2]
      have hu : w ∈ (⋃ n : ℕ, (A n) \ N) ↔ ∃ n : ℕ, w ∈ (A n) \ N := Set.mem_iUnion
      exact hu.trans ⟨fun ⟨n,hn⟩ => ⟨n,hn.1⟩, fun ⟨n,hn⟩ => ⟨n,hn,hw₀⟩⟩
    have he : P B = ⨆ n, P (A n) := by
      calc
        P B = P.completion (⋃ n, C n) := hUnion.symm
        _ = ⨆ n, P.completion (C n) := hm.measure_iUnion
        _ = ⨆ n, P (A n) := by simp_rw [hPC]
    rw [he]
    apply tendsto_atTop_iSup
    intro n m hnm
    change P (A n) ≤ P (A m)
    rw [← hPC n,← hPC m]
    exact measure_mono (hm hnm)

  have exponentialDiscountedMassTendstoUndiscountedV1
      {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsFiniteMeasure P]
      (T : Omega → ℝ) (hT : Measurable T) (hT0 : ∀ w, 0 ≤ T w)
      (a : Nat → ℝ) (ha : ∀ n, 0 ≤ a n) (hLim : Tendsto a atTop (𝓝 0)) :
      Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (Real.exp (-a n*T w)) ∂P)
        atTop (𝓝 (P univ)) := by
    rw [← lintegral_one]
    apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1)
    · exact Eventually.of_forall
        (fun n => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hT.const_mul _)))
    · exact Eventually.of_forall (fun n => Eventually.of_forall (fun w => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha n)) (hT0 w)))))
    · rw [lintegral_one]
      exact measure_ne_top P _
    · exact Eventually.of_forall (fun w => by
        have h : Tendsto (fun n => -a n*T w) atTop (𝓝 0) := by
          simpa only [neg_zero, zero_mul] using hLim.neg.mul_const (T w)
        simpa only [Real.exp_zero,ENNReal.ofReal_one,Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp h))

  have unkilledPassageUnionOfIncreasingFiniteSupremaV1
      {Omega : Type} (X : NNReal → Omega → ℝ) (w : Omega)
      (h0 : X 0 w = 0)
      (hBdd : ∀ r : NNReal, BddAbove ((fun s => X s w) '' Icc 0 r))
      (T : Nat → NNReal) (hTm : Monotone T) (hTC : ∀ r : NNReal, ∃ n, r ≤ T n)
      (x : ℝ) (hx : 0 ≤ x) :
      (Monotone (fun n => runningMaximum X (T n) w)) ∧
        (Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ↔
          ∃ n, x < runningMaximum X (T n) w) := by
    have hT (r : NNReal) : ((fun s => X s w) '' Icc 0 r).Nonempty :=
      ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    constructor
    · intro n m hnm
      unfold runningMaximum
      exact csSup_le_csSup (hBdd (T m)) (hT (T n)) (image_mono (Icc_subset_Icc_right (hTm hnm)))
    · change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≠ ⊤ ↔ _
      constructor
      · intro h
        have hn : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}.Nonempty := by
          by_contra! he
          rw [he,image_empty,sInf_empty] at h
          exact h rfl
        obtain ⟨r,hr⟩ := hn
        obtain ⟨n,hn⟩ := hTC r
        exact ⟨n,hr.2.2.trans_le (le_csSup (hBdd (T n)) ⟨r,⟨zero_le,hn⟩,rfl⟩)⟩
      · rintro ⟨n,hn⟩
        obtain ⟨v,⟨r,hr,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (hT (T n)) hn
        have hR : 0 < r := by
          by_contra! h
          have he : r = 0 := le_antisymm h zero_le
          change x < X r w at hv
          rw [he,h0] at hv
          exact (not_lt_of_ge hx) hv
        have he : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≤ (r : WithTop NNReal) :=
          sInf_le ⟨r,⟨hR,WithTop.coe_lt_top _,hv⟩,rfl⟩
        exact (he.trans_lt (WithTop.coe_lt_top _)).ne
  classical
  obtain ⟨k,U₂,hKpos,hCon,hK,hUP,hUL⟩ := actualLadderRealExponentAndPotentialV1 P X F Lup hX hLocalTime
  let c (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
  let V := U₂.map c
  let U := V.map Prod.snd
  have hc : Measurable c :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hK0 : k 0 0 = q := by
    have h := hK 0 0 le_rfl le_rfl 1
    have hs := hSurv 1
    simp only [neg_zero,zero_mul,sub_zero,Real.exp_zero,NNReal.coe_one,neg_mul,one_mul] at h hs
    have he := Real.exp_injective (h.symm.trans hs)
    linarith
  have hVm : V univ = (ENNReal.ofReal q)⁻¹ := by
    have h := hUL 0 0 le_rfl le_rfl
    simp only [neg_zero,zero_mul,sub_zero,Real.exp_zero,ENNReal.ofReal_one,lintegral_one,hK0] at h
    rw [show V = U₂.map c from rfl,Measure.map_apply hc MeasurableSet.univ,preimage_univ]
    exact h
  letI : IsFiniteMeasure V := ⟨by
    rw [hVm]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hq)))⟩
  have hULV (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂V) = (ENNReal.ofReal (k a b))⁻¹ := by
    have hMeas : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a*z.1-b*z.2))) := by fun_prop
    rw [show V = U₂.map c from rfl,lintegral_map hMeas hc]
    exact hUL a b ha hb
  have hNC (mu : Measure NNReal) [IsProbabilityMeasure mu] :
      ¬ IsSubordinatorProcess (P.prod mu) (fun t (z : Omega × NNReal) => X t z.1) := by
    intro h
    have hD : ∀ᵐ z : Omega × NNReal ∂(P.prod mu), Tendsto (fun t : NNReal => X t z.1) atTop atBot := by
      rw [ae_iff]
      have he : {z : Omega × NNReal | ¬ Tendsto (fun t : NNReal => X t z.1) atTop atBot} =
          {w | ¬ Tendsto (fun t : NNReal => X t w) atTop atBot} ×ˢ (univ : Set NNReal) := by ext z; simp
      rw [he,Measure.prod_prod,measure_univ,mul_one]
      exact ae_iff.mp hDriftsDown
    obtain ⟨z,hD',hMon⟩ := (hD.and h.2).exists
    have hE : ∀ᶠ t in atTop, X t z.1 ≤ X 0 z.1 - 1 :=
      hD'.eventually (Filter.eventually_atBot.2 ⟨X 0 z.1 - 1, fun _ h => h⟩)
    obtain ⟨t,ht⟩ := hE.exists
    have hge := hMon (zero_le : 0 ≤ t)
    linarith
  obtain ⟨mu,hmu,hExpPos,hM,hRatio⟩ :=
    scaledExponentialMaximumHasActualLadderRatioV1 P X F Lup hX hLocalTime hNC k hK V hULV
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let E (a : ℝ) (z : Omega × NNReal) := z.2/a.toNNReal
  let M (a : ℝ) (z : Omega × NNReal) := runningMaximum X (E a z) z.1
  have hX' := realLevyProcessPullsBackAlongIndependentProductV1 P mu X hX
  refine ⟨U,inferInstance,?_,?_⟩
  · intro B hB
    rw [show U = V.map Prod.snd from rfl,Measure.map_apply measurable_snd hB,
      show V = U₂.map c from rfl,Measure.map_apply hc (measurable_snd hB),hUP _ (hc (measurable_snd hB))]
    rfl
  intro x hx
  let a (n : Nat) := (1/2:ℝ)^n
  have ha (n : Nat) : 0 < a n := by dsimp [a]; positivity
  have hAnt : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [a]
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
  have hLima : Tendsto a atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let A (n : Nat) : Set (Omega × NNReal) := {z | x < M (a n) z}
  let B : Set (Omega × NNReal) := {z | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x z.1}
  have hAeA (n : Nat) : NullMeasurableSet (A n) Q :=
    (hM (a n)).1.nullMeasurable measurableSet_Ioi
  have hGood : ∀ᵐ z ∂Q, (∀ n m : Nat, n ≤ m → z ∈ A n → z ∈ A m) ∧
      (z ∈ B ↔ ∃ n : Nat, z ∈ A n) := by
    filter_upwards [hExpPos,hX'.2.1,hX'.2.2.2.2] with z hz h0 hp
    let f (t : NNReal) := X t z.1
    have hb (r : NNReal) : BddAbove (f '' Icc 0 r) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f
        (fun u => (hp u).1) (fun u => by
          rcases (hp u).2 with h | h
          · subst u; exact ⟨f 0,by simp⟩
          · exact h) r
      exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    let T (n : Nat) := E (a n) z
    have hTm : Monotone T := by
      intro n m hnm
      have hmn : (a m).toNNReal ≤ (a n).toNNReal := Real.toNNReal_mono (hAnt hnm)
      exact div_le_div_of_nonneg_left zero_le (Real.toNNReal_pos.mpr (ha m)) hmn
    have hTC (r : NNReal) : ∃ n : Nat, r ≤ T n := by
      have ht : Tendsto (fun n => (r:ℝ)*a n) atTop (𝓝 0) := by
        simpa only [mul_zero] using hLima.const_mul (r:ℝ)
      have ht' : ∀ᶠ n in atTop, (r:ℝ)*a n < (z.2:ℝ) :=
        ht.eventually (Iio_mem_nhds (by exact_mod_cast hz))
      obtain ⟨n,hn⟩ := ht'.exists
      refine ⟨n,le_of_lt ((lt_div_iff₀ (Real.toNNReal_pos.mpr (ha n))).mpr ?_)⟩
      have hco : ((a n).toNNReal:ℝ) = a n := Real.coe_toNNReal _ (ha n).le
      exact_mod_cast (show (r:ℝ)*((a n).toNNReal:ℝ) < (z.2:ℝ) by rwa [hco])
    obtain ⟨hMono,hCross⟩ := unkilledPassageUnionOfIncreasingFiniteSupremaV1
      X z.1 h0 hb T hTm hTC x hx
    exact ⟨fun n m hnm h => h.trans_le (hMono hnm),hCross⟩
  have hPL : Tendsto (fun n => Q (A n)) atTop (𝓝 (Q B)) :=
    probabilitiesOfAEIncreasingEventsConvergeV1 Q A B hAeA hGood
  let D : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi x
  have hD : MeasurableSet D := measurableSet_Ioi.preimage measurable_snd
  let T (z : ℝ × ℝ) := max z.1 0
  have hTpos : ∀ᵐ z ∂V, 0 ≤ z.1 := by
    rw [ae_iff]
    have hNeg : MeasurableSet {z : ℝ × ℝ | ¬ 0 ≤ z.1} :=
      (measurableSet_le measurable_const measurable_fst).compl
    rw [show V = U₂.map c from rfl,Measure.map_apply hc hNeg]
    have he : c ⁻¹' {z : ℝ × ℝ | ¬ 0 ≤ z.1} = ∅ := by
      ext z; simp [c,z.1.coe_nonneg]
    rw [he,measure_empty]
  have hVL : Tendsto (fun n => ∫⁻ z in D, ENNReal.ofReal (Real.exp (-a n*z.1)) ∂V)
      atTop (𝓝 (V D)) := by
    have ht : Measurable T := measurable_fst.max measurable_const
    have hT0 (z : ℝ × ℝ) : 0 ≤ T z := le_max_right _ _
    have hp := exponentialDiscountedMassTendstoUndiscountedV1 (V.restrict D)
      T ht hT0 a (fun n => (ha n).le) hLima
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at hp
    apply hp.congr'
    filter_upwards [] with n
    apply lintegral_congr_ae
    filter_upwards [hTpos.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    simp [T,max_eq_left hz]
  have haWithin : Tendsto a atTop (nhdsWithin 0 (Ici (0:ℝ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLima,Eventually.of_forall (fun n => (ha n).le)⟩
  have hKL : Tendsto (fun n => ENNReal.ofReal (k (a n) 0)) atTop (𝓝 (ENNReal.ofReal q)) := by
    rw [← hK0]
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hCon 0 le_rfl).tendsto.comp haWithin)
  have hProd : Tendsto (fun n => ENNReal.ofReal (k (a n) 0) *
      ∫⁻ z in D, ENNReal.ofReal (Real.exp (-a n*z.1)) ∂V)
      atTop (𝓝 (ENNReal.ofReal q * V D)) :=
    ENNReal.Tendsto.mul hKL (Or.inr (measure_ne_top V D)) hVL (Or.inr ENNReal.ofReal_ne_top)
  have hScale (n : Nat) : Q (A n) = ENNReal.ofReal (k (a n) 0) *
      ∫⁻ z in D, ENNReal.ofReal (Real.exp (-a n*z.1)) ∂V := by
    have he := congrArg (fun m : Measure ℝ => m (Ioi x)) (hRatio (a n) (ha n)).2
    rw [Measure.map_apply_of_aemeasurable (hM (a n)).1 measurableSet_Ioi,Measure.smul_apply,
      Measure.map_apply measurable_snd measurableSet_Ioi,
      withDensity_apply _ hD] at he
    exact he
  have hB : Q B = ENNReal.ofReal q * V D :=
    tendsto_nhds_unique (hPL.congr' (Eventually.of_forall hScale)) hProd
  have hP : Q B = P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} := by
    have hEq : B = {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} ×ˢ
      (univ : Set NNReal) := by ext z; simp [B]
    rw [hEq,show Q = P.prod mu from rfl,Measure.prod_prod,measure_univ,mul_one]
  have hUd : U (Ioi x) = V D := Measure.map_apply measurable_snd measurableSet_Ioi
  simpa only [hP,hUd] using hB
