-- Prove2me | solution 1 for Noba2018.Periodic.verification_finite_horizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:06:56.226483+00:00
-- url     : https://prove2.me/submissions/a9cc5033-7c6a-4302-afc8-0b2950218e34

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_a0.hex_ee.Thm_Noba2018_Periodic_clock_properties
import Theorems.hex_31.hex_d3.Thm_Noba2018_Periodic_verification_finite_horizon_of_smooth_hjb_budget
import Mathlib
import Theorems.hex_e3.hex_04.Thm_Noba2018_Periodic_remove_upper_cap_from_closed_stopped_budget
import Theorems.hex_a3.hex_6b.Thm_Noba2018_Periodic_periodic_reserve_cadlag
import Theorems.hex_0e.hex_a1.Thm_Noba2018_Periodic_strict_ruin_stopping_time_of_adapted
import Theorems.hex_0a.hex_a8.Thm_Noba2018_Periodic_finite_horizon_verification_smooth_hjb_localized
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_2b.hex_42.Thm_Noba2018_Periodic_policy_paid_adapted
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false


namespace Noba2018.Periodic

private theorem verification_finite_horizon_at_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r x : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (f : ℝ → ℝ) :
    (∫⁻ ω, (∑' n, if T n ω ≤ 0 ∧
          (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
          ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
        (if (0 : ℝ≥0∞) < ruin L x T a ω then
          ENNReal.ofReal (Real.exp (-q*((0 : ℝ≥0) : ℝ))*f (reserve L x T a 0 ω))
         else 0) ∂P) ≤ ENNReal.ofReal (f x) := by
  letI : IsProbabilityMeasure P := L.isProbability
  have hp (ω : Ω) (n : ℕ) : 0 < T n ω :=
    (hT.2.2.1 ω).1.trans_le ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le n))
  refine (lintegral_mono (g := fun _ : Ω => ENNReal.ofReal (f x)) ?_).trans ?_
  · intro ω
    have hRes : reserve L x T a 0 ω = x := by
      simp only [reserve,riskProcess,L.X_zero,add_zero,paid,
        if_neg (not_le_of_gt (hp ω _)),tsum_zero,sub_zero]
    have hCash : (∑' n, if T n ω ≤ 0 ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) = 0 := by
      have hh (n : ℕ) : ¬ (T n ω ≤ 0 ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω) :=
        fun h => (not_le_of_gt (hp ω n)) h.1
      simp only [if_neg (hh _),tsum_zero]
    dsimp only
    rw [hCash, zero_add, hRes]
    split <;> simp
  · simp

end Noba2018.Periodic

open Noba2018.Periodic

private theorem smoothBudgetOfObservationContinuityLocal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hClockCont : ∀ᵐ ω ∂P, ∀ n, ContinuousAt (L.X · ω) (T n ω))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hnonneg : ∀ x, 0 ≤ g x)
    (hleft : ∃ a > 0, ∀ y ≤ -a, g y = 0)
    (hHJB : ∀ x ≥ 0, L.GeneratorIntegrable g x ∧ discountedGenerator L q g x+r*intervention g x ≤ 0) :
    ∀ x ≥ 0, ∀ a' : ℕ → Ω → ℝ, IsPolicy L x T a' →
      ∀ t : ℝ≥0,
        (∫⁻ ω, (∑' n, if T n ω ≤ t ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a' ω then
          ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a' n ω) else 0) +
          (if (t : ℝ≥0∞) < ruin L x T a' ω then
            ENNReal.ofReal (Real.exp (-q*(t : ℝ))*g (reserve L x T a' t ω)) else 0) ∂P) ≤
          ENNReal.ofReal (g x) := by
  intro x hx a' ha' H
  by_cases hH : H = 0
  · subst H
    exact verification_finite_horizon_at_zero L q r x T hT a' g
  letI : 𝓕.IsRightContinuous := hL.2.1
  let U := reserve L x T a'
  let τ := ruin L x T a'
  have hObs := observation_measurability L hL r T hT
  have hp := policy_paid_adapted L hL x T a' ha' hObs.2.1
  have hU : Adapted 𝓕 U := fun t => (measurable_const.add (L.adapted t)).sub (hp t)
  have hc := periodic_reserve_cadlag L r x T hT a'
  have hτ : IsStoppingTime 𝓕 τ :=
    strict_ruin_stopping_time_of_adapted 𝓕 U hU hc.1
  obtain ⟨a,ha,hzero⟩ := hleft
  refine remove_upper_cap_from_closed_stopped_budget U (fun t => (hU t).mono (𝓕.le t) le_rfl)
    hc.1 (fun ω t ht => ⟨_,hc.2 ω t ht⟩) T hT.2.1 a' ha'.1 τ hτ H x q g
    hg.continuous.measurable (strict_upper_exit_stopping_time_of_adapted 𝓕 U hU hc.1) ?_
  intro R hR
  exact finite_horizon_verification_smooth_hjb_localized L hL q r x R hq.le hx hR T hT
    hClockCont a' ha' H (lt_of_le_of_ne zero_le (Ne.symm hH)) g hg hnonneg a ha hzero
    (fun z hz => (hHJB z hz).2)

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ) (a : ℝ → ℕ → Ω → ℝ)
    (hzero : ∀ x < 0, f x = 0)
    (hnonneg : ∀ x, 0 ≤ f x) (hcont : ContinuousOn f (Ici 0))
    (hsmooth : KLP2012.SufficientlySmooth L f)
    (hatt : ∀ x ≥ 0, IsPolicy L x T (a x) ∧
      policyValue L q x T (a x) = ENNReal.ofReal (f x))
    (hgen : ∀ x > 0, L.GeneratorIntegrable f x ∧
      discountedGenerator L q f x+r*intervention f x ≤ 0) :
    ∀ x ≥ 0, ∀ a' : ℕ → Ω → ℝ, IsPolicy L x T a' →
      ∀ t : ℝ≥0,
        (∫⁻ ω, (∑' n, if T n ω ≤ t ∧
          (T n ω : ℝ≥0∞) ≤ ruin L x T a' ω then
          ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a' n ω) else 0) +
          (if (t : ℝ≥0∞) < ruin L x T a' ω then
            ENNReal.ofReal (Real.exp (-q*(t : ℝ))*f (reserve L x T a' t ω))
           else 0) ∂P) ≤ ENNReal.ofReal (f x) := by
  exact verification_finite_horizon_of_smooth_hjb_budget L hL q r T hT f hzero hnonneg hcont
    hsmooth hgen (smoothBudgetOfObservationContinuityLocal
      L hL q r hq T hT (clock_properties L hL r hT.1 T hT).2.2)




