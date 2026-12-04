-- Prove2me | solution 1 for actualSurvivingLadderMarginalsAndLaplaceOnAnySpaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:11:16.332912+00:00
-- url     : https://prove2.me/submissions/9a42561f-8b3e-4906-b570-730e38d9792a

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Theorems.hex_fc.hex_d4.Thm_arbitraryLIntegralPreservedByCompletionV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

open scoped Topology
theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (κ : ℝ → ℝ) (a : ℝ)
    (hLap : ∀ θ : ℝ, a ≤ θ → ∀ r : NNReal,
      (∫ w, let tau := inverseLocalTime L r w
        if tau = ⊤ then (0 : ℝ) else Real.exp (-θ*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(r:ℝ)*κ θ)) :
    ∃ K : ℝ → Measure ℝ, Measurable K ∧
      (∀ r B, MeasurableSet B →
        K r B = P {w | let tau := inverseLocalTime L r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B}) ∧
      (∀ r, K r (Iio 0) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ, a ≤ θ →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂K t) =
          ENNReal.ofReal (Real.exp (-t*κ θ))) := by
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
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Ω P → Ω := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Ω P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Ω P) := L t w
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hLm (t : NNReal) : Measurable (L t) := (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  have hLm' (t : NNReal) : Measurable (L' t) := (hLm t).comp hpi
  have hMono : ∀ᵐ w ∂P.completion, Monotone (fun t => L' t w) := hL.2.2.2.1.mono (fun _ h => h.2.1)
  obtain ⟨I,H,J,hI,hH,hJ,hAE,hJrep,hJev⟩ :=
    actualBivariateLadderKernelMeasurableV1 P.completion X' L' hX' hLm' hMono
  let K (r : ℝ) := (J r).map Prod.snd
  have hK : Measurable K := (Measure.measurable_map Prod.snd measurable_snd).comp hJ
  have hB (r : ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
      K r B = P {w | let tau := inverseLocalTime L r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B} := by
    rw [show K r = (J r).map Prod.snd from rfl,Measure.map_apply measurable_snd hB,
      hJev r _ (measurable_snd hB)]
    rfl
  have hNonneg : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hw hPath
    intro t
    obtain ⟨v,hv⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun t => X t w) (fun t => (hPath t).1) (fun t => by
        rcases (hPath t).2 with h | h
        · subst t; exact ⟨X 0 w,by simp⟩
        · exact h) t
    rw [← hw]
    exact le_csSup ⟨v,fun y ⟨s,hs,hy⟩ => hy ▸ hv ⟨⟨s,hs⟩,rfl⟩⟩ ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hSupp (r : ℝ) : K r (Iio 0) = 0 := by
    rw [hB r _ measurableSet_Iio]
    have he : ∀ᵐ w ∂P, ¬(let tau := inverseLocalTime L r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ Iio 0) := by
      filter_upwards [hNonneg] with w hw
      exact fun h => (hw _).not_gt h.2
    simpa only [not_not] using ae_iff.mp he
  refine ⟨K,hK,hB,hSupp,?_⟩
  intro t ht θ hθ
  let e (y : ℝ) := ENNReal.ofReal (Real.exp (-θ*y))
  have he : Measurable e := by unfold e; fun_prop
  let g (w : Ω) : ℝ := let tau := inverseLocalTime L t.toNNReal w
    if tau = ⊤ then 0 else Real.exp (-θ*runningMaximum X (tau.untopD 0) w)
  have hg : (∫ w, g w ∂P) = Real.exp (-t*κ θ) := by
    simpa only [g,Real.coe_toNNReal t ht] using hLap θ hθ t.toNNReal
  have hgInt : Integrable g P := by
    by_contra hn
    rw [integral_undef hn] at hg
    exact (Real.exp_pos _).ne' hg.symm
  have hg0 : 0 ≤ᵐ[P] g := Filter.Eventually.of_forall fun w => by
    change (0:ℝ) ≤ if inverseLocalTime L t.toNNReal w = ⊤ then 0 else _
    split <;> positivity
  have hp : Measurable (fun w : NullMeasurableSpace Ω P => (t,w)) :=
    measurable_const.prodMk measurable_id
  have hAlive : MeasurableSet {w : NullMeasurableSpace Ω P | I (t,w) ≠ ⊤} :=
    ((hI.comp hp) (measurableSet_singleton ⊤)).compl
  change (∫⁻ y, e y ∂K t) = _
  rw [show K t = (J t).map Prod.snd from rfl,lintegral_map he measurable_snd,
    hJrep t]
  rw [lintegral_map (show Measurable (fun z : ℝ × ℝ => e z.2) from he.comp measurable_snd)
    (show Measurable (fun w : NullMeasurableSpace Ω P => H (t,w)) from hH.comp hp),← lintegral_indicator hAlive]
  have hEq :
      ({w : NullMeasurableSpace Ω P | I (t,w) ≠ ⊤}).indicator
        (fun w => e (H (t,w)).2) =ᵐ[P.completion]
        (fun w : NullMeasurableSpace Ω P => ENNReal.ofReal (g w)) := by
    filter_upwards [hAE] with w hw
    obtain ⟨hi,hh⟩ := hw t
    by_cases htau : inverseLocalTime L' t.toNNReal w = ⊤
    · rw [indicator_of_notMem (show w ∉ {z | I (t,z) ≠ ⊤} from fun h => h (hi.trans htau))]
      change 0 = ENNReal.ofReal (if inverseLocalTime L' t.toNNReal w = ⊤ then (0:ℝ) else _)
      rw [if_pos htau,ENNReal.ofReal_zero]
    · rw [indicator_of_mem (show w ∈ {z | I (t,z) ≠ ⊤} from hi.trans_ne htau),hh]
      change e _ = ENNReal.ofReal (if inverseLocalTime L' t.toNNReal w = ⊤ then (0:ℝ) else _)
      rw [if_neg htau]
      rfl
  rw [lintegral_congr_ae hEq]
  exact (arbitraryLIntegralPreservedByCompletionV1 P (fun w : Ω => ENNReal.ofReal (g w))).trans
    ((ofReal_integral_eq_lintegral_ofReal hgInt hg0).symm.trans (congrArg ENNReal.ofReal hg))
