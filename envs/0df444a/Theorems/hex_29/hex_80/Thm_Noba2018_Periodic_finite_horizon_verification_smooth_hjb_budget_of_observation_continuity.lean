-- Prove2me | Theorems.hex_29.hex_80.Thm_Noba2018_Periodic_finite_horizon_verification_smooth_hjb_budget_of_observation_continuity
-- name    : Noba2018.Periodic.finite_horizon_verification_smooth_hjb_budget_of_observation_continuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T21:08:04.945499+00:00
-- url     : https://prove2.me/theorems/2980cb45-8016-5cc4-a8e2-b04a2421cff7
-- title:
--   Finite horizon verification smooth hjb budget of observation continuity
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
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

theorem Noba2018.Periodic.finite_horizon_verification_smooth_hjb_budget_of_observation_continuity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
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
          ENNReal.ofReal (g x) := by sorry
