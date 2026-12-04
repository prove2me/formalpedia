-- Prove2me | solution 1 for exactActualStoppedLadderModelHasGenuineJointTripletV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:07:27.420869+00:00
-- url     : https://prove2.me/submissions/98fb3101-c691-4ad4-a5a0-14ca46ab4055

import Theorems.hex_1f.hex_79.Thm_exactActualStoppedLadderModelHasIdentifiedKilledTransformV1
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_1a.hex_97.Thm_bivariateLifetimeModelJointLaplaceGivesGenuineTripletAndScalarLawsV1
import Mathlib.MeasureTheory.Constructions.Pi

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

private theorem independentPositiveLifetimeSubtractsKillingRateV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → WithTop NNReal) (hD : Measurable D)
    (Y : Ω → ℝ) (hY : Measurable Y) (hInd : IndepFun D Y P)
    (s : NNReal) (η k : ℝ)
    (hS : P {w | (s:WithTop NNReal) < D w} =
      ENNReal.ofReal (Real.exp (-η*(s:ℝ))))
    (hExp : (∫ w, if (s:WithTop NNReal) < D w then Y w else 0 ∂P) =
      Real.exp (-(s:ℝ)*k)) :
    (∫ w, Y w ∂P) = Real.exp (-(s:ℝ)*(k-η)) := by
  let I (d : WithTop NNReal) : ℝ := if (s:WithTop NNReal) < d then 1 else 0
  have hI : Measurable I := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hInd' := hInd.comp hI measurable_id
  have hProd := hInd'.integral_mul_eq_mul_integral
    (hI.comp hD).aestronglyMeasurable hY.aestronglyMeasurable
  change (∫ w, I (D w)*Y w ∂P) = (∫ w, I (D w) ∂P)*(∫ w, Y w ∂P) at hProd
  have hA : MeasurableSet {w | (s:WithTop NNReal) < D w} := hD measurableSet_Ioi
  have h1 : (∫ w, I (D w) ∂P) = Real.exp (-η*(s:ℝ)) := by
    have hEq : (fun w => I (D w)) =
        {w | (s:WithTop NNReal) < D w}.indicator (fun _ => (1:ℝ)) := by
      funext w
      by_cases h : (s:WithTop NNReal) < D w
      · rw [show I (D w) = 1 from if_pos h,indicator_of_mem
          (show w ∈ {w | (s:WithTop NNReal) < D w} from h)]
      · rw [show I (D w) = 0 from if_neg h,indicator_of_notMem
          (show w ∉ {w | (s:WithTop NNReal) < D w} from h)]
    rw [hEq,integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one]
    change (P {w | (s:WithTop NNReal) < D w}).toReal = _
    rw [hS,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h2 : (fun w => if (s:WithTop NNReal) < D w then Y w else 0) =
      fun w => I (D w)*Y w := by
    funext w
    by_cases h : (s:WithTop NNReal) < D w
    · rw [if_pos h,show I (D w) = 1 from if_pos h,one_mul]
    · rw [if_neg h,show I (D w) = 0 from if_neg h,zero_mul]
  rw [h2,hProd,h1] at hExp
  apply mul_left_cancel₀ (Real.exp_pos (-η*(s:ℝ))).ne'
  rw [hExp,← Real.exp_add]
  congr 1
  ring

private theorem residualBivariateRateVanishesAtOriginByUnitMassV1
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : NNReal → Ω → NNReal × NNReal)
    (κ : ℂ → ℂ → ℂ) (η : ℝ)
    (hC : ContinuousOn (fun z : ℂ × ℂ => κ z.1 z.2)
      {z : ℂ × ℂ | 0 ≤ z.1.re ∧ 0 ≤ z.2.re})
    (hL : ∀ (t : NNReal) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∫ w, Real.exp (-a*((Y t w).1:ℝ)-b*((Y t w).2:ℝ)) ∂Q) =
      Real.exp (-(t:ℝ)*((κ a b).re-η))) :
    η = (κ 0 0).re ∧
      Tendsto (fun a : ℝ => (κ (a:ℂ) (a:ℂ)).re-η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 := hL 1 0 0 le_rfl le_rfl
  have hh : (1:ℝ) = Real.exp (-((κ 0 0).re-η)) := by
    simpa [integral_const] using h0
  rw [← Real.exp_zero] at hh
  have hη := Real.exp_injective hh
  have hη' : η = (κ 0 0).re := by linarith
  refine ⟨hη',?_⟩
  let S : Set (ℂ × ℂ) := {z | 0 ≤ z.1.re ∧ 0 ≤ z.2.re}
  let f (a : ℝ) : ℂ × ℂ := (a,a)
  have hf : Continuous f := Complex.continuous_ofReal.prodMk Complex.continuous_ofReal
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝[S] (0,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [f] using (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a ha
      have h : (0:ℝ) < a := ha
      exact ⟨by simpa [f] using h.le,by simpa [f] using h.le⟩
  have hk : Tendsto (fun a : ℝ => κ (a:ℂ) (a:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (κ 0 0)) :=
    (hC (0,0) (show (0,0) ∈ S by simp [S])).tendsto.comp ht
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hk
  simpa only [hη',sub_self,Function.comp_def] using (hr.sub_const η)

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hM : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w)
    (hZ : IsBivariateSubordinator Q Z) (hZero : ∀ w, Z 0 w = (0,0))
    (hE : Measurable E) (η : ℝ) (hη : 0 ≤ η)
    (hE0 : η = 0 → ∀ w, E w = ⊤)
    (hInd : IndepFun E (fun w t => Z t w) Q)
    (hS : ∀ t : NNReal, Q {w | (t:WithTop NNReal) < E w} =
      ENNReal.ofReal (Real.exp (-η*(t:ℝ))))
    (κ : ℂ → ℂ → ℂ)
    (hC : ContinuousOn (fun z : ℂ × ℂ => κ z.1 z.2)
      {z : ℂ × ℂ | 0 ≤ z.1.re ∧ 0 ≤ z.2.re})
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ s : NNReal,
      (∫ w, let t := inverseLocalTime L s w
        if t = ⊤ then (0:ℂ) else Complex.exp (-
          (a*(↑((t.untopD 0:NNReal):ℝ):ℂ)+
           b*(↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
        Complex.exp (-(↑(s:ℝ):ℂ)*κ a b)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let Y (t : NNReal) (w : Ω) := ((inverseLocalTime L t w).untopD 0,
      (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
    let A (w : Ω) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < D w then (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal))
      else (⊤,⊤)
    let B (w : Γ) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < E w then (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal))
      else (⊤,⊤)
    Measurable A → Measure.map A P = Measure.map B Q →
    ∃ (dT dH : ℝ) (Pi : Measure (ℝ × ℝ)), Pi {(0,0)} = 0 ∧
      Kyprianou.Ch05.IsKilledBivariateSubordinator Q
        (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH Pi := by
  dsimp only
  intro hA hLaw
  have hKill := exactActualStoppedLadderModelHasIdentifiedKilledTransformV1
    P Q X L Z E hM hZ.1 hE κ hκ hA hLaw
  have hUnkill (t : NNReal) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (∫ w, Real.exp (-a*((Z t w).1:ℝ)-b*((Z t w).2:ℝ)) ∂Q) =
      Real.exp (-(t:ℝ)*((κ a b).re-η)) := by
    let G (z : NNReal → NNReal × NNReal) : ℝ :=
      Real.exp (-a*((z t).1:ℝ)-b*((z t).2:ℝ))
    have h1 : Measurable (fun z : (NNReal → NNReal × NNReal) => ((z t).1:ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply t).fst
    have h2 : Measurable (fun z : (NNReal → NNReal × NNReal) => ((z t).2:ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply t).snd
    have hG : Measurable G :=
      Real.continuous_exp.measurable.comp ((measurable_const.mul h1).sub (measurable_const.mul h2))
    have hm : Measurable (fun w => G (fun t => Z t w)) :=
      hG.comp (measurable_pi_lambda _ hZ.1)
    have hi : IndepFun E (fun w => G (fun t => Z t w)) Q :=
      hInd.comp measurable_id hG
    exact independentPositiveLifetimeSubtractsKillingRateV1 Q E hE _ hm hi t η (κ a b).re
      (hS t) (hKill a b ha hb t)
  have hRate := (residualBivariateRateVanishesAtOriginByUnitMassV1 Q Z κ η hC hUnkill).2
  exact bivariateLifetimeModelJointLaplaceGivesGenuineTripletAndScalarLawsV1
    Q Z E η hZ hZero hE hη hE0 hS hInd (fun a b => (κ a b).re-η) hUnkill hRate
