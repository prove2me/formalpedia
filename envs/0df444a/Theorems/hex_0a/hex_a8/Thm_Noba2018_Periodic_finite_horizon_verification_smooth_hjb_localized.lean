-- Prove2me | Theorems.hex_0a.hex_a8.Thm_Noba2018_Periodic_finite_horizon_verification_smooth_hjb_localized
-- name    : Noba2018.Periodic.finite_horizon_verification_smooth_hjb_localized
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T21:02:20.717741+00:00
-- url     : https://prove2.me/theorems/0aa87e8b-5880-5d15-851e-27a19e4e4475
-- title:
--   Finite horizon verification smooth hjb localized
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
import Theorems.hex_a3.hex_6b.Thm_Noba2018_Periodic_periodic_reserve_cadlag
import Theorems.hex_26.hex_e2.Thm_Noba2018_Periodic_closed_stopped_source_mesh_integral_tendsto
import Theorems.hex_f7.hex_aa.Thm_Noba2018_Periodic_periodic_expected_closed_stopped_ledger
import Theorems.hex_dd.hex_29.Thm_Noba2018_Periodic_expected_closed_stopped_drift_plus_clipped_gain_le_zero
import Theorems.hex_91.hex_5d.Thm_Noba2018_Periodic_periodic_closed_localized_budget_of_real_ledger
import Theorems.hex_e3.hex_04.Thm_Noba2018_Periodic_remove_upper_cap_from_closed_stopped_budget
import Theorems.hex_0e.hex_a1.Thm_Noba2018_Periodic_strict_ruin_stopping_time_of_adapted
import Theorems.hex_70.hex_50.Thm_Noba2018_Periodic_real_closed_observation_gain_compensation
import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_2b.hex_42.Thm_Noba2018_Periodic_policy_paid_adapted
import Theorems.hex_5a.hex_e1.Thm_AvramDividend_Classical_avram_wave3_04_strongAdapted_leftContinuous_predictable

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.finite_horizon_verification_smooth_hjb_localized {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r x R : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hR : x < R)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hClockCont : ∀ᵐ ω ∂P, ∀ n, ContinuousAt (L.X · ω) (T n ω))
    (p : ℕ → Ω → ℝ) (hp : IsPolicy L x T p)
    (H : ℝ≥0) (hH : 0 < H)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (a : ℝ) (ha : 0 < a) (hzero : ∀ y ≤ -a, g y = 0)
    (hHJB : ∀ z ≥ 0, discountedGenerator L q g z+r*intervention g z ≤ 0) :
    let U := reserve L x T p
    let τ := ruin L x T p
    let σ := fun ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)
    (∫⁻ ω,
      (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ min (τ ω) (σ ω) then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*p n ω) else 0) +
      (if (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ ω then
        ENNReal.ofReal (Real.exp (-q*(H : ℝ))*g (U H ω)) else 0) ∂P) ≤
      ENNReal.ofReal (g x) := by sorry
