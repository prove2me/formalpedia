-- Prove2me | solution 1 for Kyprianou.Ch06.independentExponentialClockSupremumRewardTransport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:56:40.493512+00:00
-- url     : https://prove2.me/submissions/30207225-67bc-4f71-a7f5-aad0cd395dbd

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_59.hex_00.Thm_Kyprianou_Ch06_independentExponentialClockCoordinateLaw
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Independent exponential observation of the running maximum agrees with product observation. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (p beta : ℝ) (hp : 0 < p) (hb : 0 ≤ beta)
    (e : Omega → NNReal) (he : Measurable e)
    (hLaw : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    (∫ z : Omega × ℝ, Real.exp (-beta*runningMaximum X z.2.toNNReal z.1) ∂P.prod (expMeasure p)) =
      ∫ w, Real.exp (-beta*runningMaximum X (e w) w) ∂P := by
  have hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) := by
    filter_upwards [Bridges.genericCadlag P X hX.2.2.2.2,hX.2.2.2.2,hX.2.1] with w hc hr hz
    exact ⟨hz,fun t => (hr t).1,fun t => by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hc 1 t⟩
  let Q := expMeasure p
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  have hMap := independentExponentialClockCoordinateLaw P X hX.1 p hp e he
    (fun t => by rw [hLaw t,ENNReal.toReal_ofReal (Real.exp_pos _).le]) hInd
  obtain ⟨S,hS,hSeq⟩ := canonicalPathMeasurablePrefixSupremum
  let path : Omega → NNReal → ℝ := fun w t => X t w
  let L (z : NNReal × (NNReal → ℝ)) := (S z).toReal
  have hL : Measurable L := hS.ennreal_toReal
  let G (z : NNReal × (NNReal → ℝ)) := ENNReal.ofReal (Real.exp (-beta * L z))
  have hG : Measurable G := ((measurable_const.mul hL).exp).ennreal_ofReal
  let F (z : Omega × ℝ) := (z.2.toNNReal,path z.1)
  let E (w : Omega) := (e w,path w)
  have hpm : Measurable path := measurable_pi_lambda _ hX.1
  have hF : Measurable F := (continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
    (hpm.comp measurable_fst)
  have hE : Measurable E := he.prodMk hpm
  have hTr (K : NNReal × (NNReal → ℝ) → ENNReal) (hK : Measurable K) :
      (∫⁻ z, K (F z) ∂P.prod Q) = ∫⁻ w, K (E w) ∂P := by
    rw [← lintegral_map hK hF,← hMap,lintegral_map hK hE]
  have hmax (w : Omega) (hz : X 0 w = 0) (h : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) (t : NNReal) :
      0 ≤ runningMaximum X t w := by
    rw [runningMaximum,← hz]
    exact le_csSup (h t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have heq (w : Omega) (hz : X 0 w = 0) (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
      (h : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) (t : NNReal) :
      L (t,path w) = runningMaximum X t w := by
    dsimp only [L,path]
    rw [hSeq _ (hz) hr h]
    change (ENNReal.ofReal (runningMaximum X t w)).toReal = _
    exact ENNReal.toReal_ofReal (hmax w hz h t)
  have hGood : ∀ᵐ z ∂P.prod Q, X 0 z.1 = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s z.1) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s z.1) '' Icc 0 t)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae hpath
  have hG1 : (∫⁻ z : Omega × ℝ, ENNReal.ofReal (Real.exp (-beta *
      runningMaximum X z.2.toNNReal z.1)) ∂P.prod Q) = ∫⁻ w, G (E w) ∂P := by
    rw [← hTr G hG]
    apply lintegral_congr_ae
    filter_upwards [hGood] with z hz
    dsimp only [G,F]
    rw [heq z.1 hz.1 hz.2.1 hz.2.2]
  have hG2 : (∫⁻ w, G (E w) ∂P) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-beta * runningMaximum X (e w) w)) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hpath] with w hw
    dsimp only [G,E]
    rw [heq w hw.1 hw.2.1 hw.2.2]
  have hEm : AEMeasurable (fun w => runningMaximum X (e w) w) P := by
    refine (hL.comp hE).aemeasurable.congr ?_
    filter_upwards [hpath] with w hw
    exact heq w hw.1 hw.2.1 hw.2.2 _
  have hFm : AEMeasurable (fun z : Omega × ℝ => runningMaximum X z.2.toNNReal z.1) (P.prod Q) := by
    refine (hL.comp hF).aemeasurable.congr ?_
    filter_upwards [hGood] with z hz
    exact heq z.1 hz.1 hz.2.1 hz.2.2 _
  have h1 : AEStronglyMeasurable (fun z : Omega × ℝ =>
      Real.exp (-beta * runningMaximum X z.2.toNNReal z.1)) (P.prod Q) :=
    ((aemeasurable_const.mul hFm).exp.aestronglyMeasurable)
  have h2 : AEStronglyMeasurable (fun w => Real.exp (-beta * runningMaximum X (e w) w)) P :=
    ((aemeasurable_const.mul hEm).exp.aestronglyMeasurable)
  change (∫ z : Omega × ℝ, Real.exp (-beta * runningMaximum X z.2.toNNReal z.1) ∂P.prod Q) = _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) h1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) h2,
    hG1,hG2]
