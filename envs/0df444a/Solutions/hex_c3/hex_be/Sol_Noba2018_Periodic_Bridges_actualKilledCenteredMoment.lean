-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actualKilledCenteredMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:46:44.292473+00:00
-- url     : https://prove2.me/submissions/9be0f209-28b1-4d4c-b473-4c4b2c25086d

import Theorems.hex_fd.hex_97.Thm_Noba2018_Periodic_Bridges_discountedExponentialClockMoment
import Theorems.hex_fd.hex_cb.Thm_Noba2018_Periodic_Bridges_bochnerNonnegativeMomentOfLIntegral
import Theorems.hex_26.hex_61.Thm_Noba2018_Periodic_Bridges_killedSquareControl
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < (tauMinus (shifted L.X y) 0 w.1 : ℝ≥0∞)}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    let H (w : Ω × ℝ) := (Real.exp (s*L.X w.2.toNNReal w.1)-1)^2
    ∀ᶠ r in atTop, ∀ y : ℝ, Integrable H (M r y) ∧
      (∫ w, H w ∂M r y) ≤ r/(r+(q-L.ψ (2*s)))-2*(r/(r+(q-L.ψ s)))+r/(r+q) := by
  let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < (tauMinus (shifted L.X y) 0 w.1 : ℝ≥0∞)}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  let D (w : Ω × ℝ) := ENNReal.ofReal (Real.exp (-q*w.2))
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  have hD : Measurable D := ((measurable_const.mul measurable_snd).exp).ennreal_ofReal
  have hXj := rightContinuous_measurable_sections_joint_evaluation L.X
    (fun t => (L.adapted t).mono (𝓕.le t) le_rfl) L.rightCont
  have hX : Measurable X := hXj.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
  have hψ0 : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (L.ψ s-q),
    eventually_gt_atTop (L.ψ (2*s)-q)] with r hr h1 h2
  intro y
  let Q := P.prod (expMeasure r)
  let N := Q.withDensity D
  have hM : M r y ≤ N := by
    refine withDensity_mono (Eventually.of_forall (fun w => ?_))
    change Set.indicator {z : Ω × ℝ | ENNReal.ofReal z.2 <
        (tauMinus (shifted L.X y) 0 z.1 : ℝ≥0∞)} D w ≤ D w
    by_cases hw : w ∈ {z : Ω × ℝ | ENNReal.ofReal z.2 <
        (tauMinus (shifted L.X y) 0 z.1 : ℝ≥0∞)}
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      exact zero_le
  have HM (u : ℝ) (hu : 0 ≤ u) (hdom : L.ψ u < q+r) :
      Integrable (fun w => Real.exp (u*X w)) N ∧
        (∫ w, Real.exp (u*X w) ∂N) = r/(q+r-L.ψ u) := by
    let F (w : Ω × ℝ) := Real.exp (u*X w)
    have hF : Measurable F := (measurable_const.mul hX).exp
    have H := Noba2018.Periodic.Bridges.discountedExponentialClockMoment L q r u hr hu hdom
    apply Noba2018.Periodic.Bridges.bochnerNonnegativeMomentOfLIntegral N F hF
      (Eventually.of_forall (fun _ => Real.exp_nonneg _)) _ (div_nonneg hr.le (sub_nonneg.mpr hdom.le))
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hF.ennreal_ofReal]
    exact H
  have h0 := HM 0 le_rfl (by rw [hψ0]; positivity)
  have hau : L.ψ s < q+r := by linarith
  have hb : L.ψ (2*s) < q+r := by linarith
  simp only [zero_mul,Real.exp_zero,hψ0,sub_zero] at h0
  have hQ := Noba2018.Periodic.Bridges.killedSquareControl (M r y) N hM X s
    (r/(q+r)) (r/(q+r-L.ψ s)) (r/(q+r-L.ψ (2*s)))
    h0.1 (HM s hs.le hau).1 (HM (2*s) (by positivity) hb).1
    h0.2 (HM s hs.le hau).2 (HM (2*s) (by positivity) hb).2
  refine ⟨hQ.1,hQ.2.trans_eq ?_⟩
  rw [show q+r-L.ψ (2*s) = r+(q-L.ψ (2*s)) by ring,
    show q+r-L.ψ s = r+(q-L.ψ s) by ring, add_comm q r]
