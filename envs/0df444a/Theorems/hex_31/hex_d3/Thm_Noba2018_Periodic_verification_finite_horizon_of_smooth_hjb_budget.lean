-- Prove2me | Theorems.hex_31.hex_d3.Thm_Noba2018_Periodic_verification_finite_horizon_of_smooth_hjb_budget
-- name    : Noba2018.Periodic.verification_finite_horizon_of_smooth_hjb_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:58:44.000472+00:00
-- url     : https://prove2.me/theorems/31d34a1a-7df1-54cb-b49b-b508cc8131e7
-- title:
--   Remove Smoothing in the Finite-Horizon HJB Budget
-- statement:
--   Apply Fatou with the fixed actual cash and convergence of the smooth terminal values on the nonnegative surviving reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_79.hex_3f.Thm_Noba2018_Periodic_policy_measurability
import Theorems.hex_06.hex_7c.Thm_Noba2018_Periodic_one_sided_smooth_hjb_probability_average
import Theorems.hex_6a.hex_27.Thm_Noba2018_Periodic_periodicPositiveShiftAverageLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.verification_finite_horizon_of_smooth_hjb_budget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ)
    (hzero : ∀ t < 0, f t = 0) (hNN : ∀ t, 0 ≤ f t)
    (hC : ContinuousOn f (Ici 0)) (hSmooth : KLP2012.SufficientlySmooth L f)
    (hHJB : ∀ t > 0, L.GeneratorIntegrable f t ∧ discountedGenerator L q f t+r*intervention f t ≤ 0) :
    let budget (g : ℝ → ℝ) (x : ℝ) (a : ℕ → Ω → ℝ) (H : ℝ≥0) : ℝ≥0∞ :=
      ∫⁻ ω, (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
      (if (H : ℝ≥0∞) < ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(H : ℝ))*g (reserve L x T a H ω)) else 0) ∂P
    (∀ g : ℝ → ℝ, ContDiff ℝ 2 g → (∀ t, 0 ≤ g t) →
      (∃ b > 0, ∀ t ≤ -b, g t = 0) →
      (∀ t ≥ 0, L.GeneratorIntegrable g t ∧ discountedGenerator L q g t+r*intervention g t ≤ 0) →
      ∀ x ≥ 0, ∀ a : ℕ → Ω → ℝ, IsPolicy L x T a → ∀ H : ℝ≥0,
        budget g x a H ≤ ENNReal.ofReal (g x)) →
    ∀ x ≥ 0, ∀ a : ℕ → Ω → ℝ, IsPolicy L x T a → ∀ H : ℝ≥0,
      budget f x a H ≤ ENNReal.ofReal (f x) := by sorry
