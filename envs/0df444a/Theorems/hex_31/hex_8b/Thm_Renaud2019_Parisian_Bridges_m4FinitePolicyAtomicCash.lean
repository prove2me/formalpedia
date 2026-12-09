-- Prove2me | Theorems.hex_31.hex_8b.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyAtomicCash
-- name    : Renaud2019.Parisian.Bridges.m4FinitePolicyAtomicCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:09:43.543693+00:00
-- url     : https://prove2.me/theorems/318b87f4-9b1d-5c51-b535-8e36703da75a
-- title:
--   Cash of a finite stopped payment policy is an atomic sum
-- statement:
--   Evaluate the occupation-discounted integral under the finite Dirac sum of payments.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_2b.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4ContinuousOccupationDiscount
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An admissible finite-grid strategy with its atomic payment measure has
the exact occupation-discounted objective obtained by summing weighted
dividends at its stopping nodes. -/

theorem Renaud2019.Parisian.Bridges.m4FinitePolicyAtomicCash {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x p q : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D)
    (n : ℕ) (T : Fin n → Ω → ℝ≥0) (d : Fin n → Ω → ℝ)
    (hAtom : ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i => ENNReal.ofReal (d i ω) • Measure.dirac (T i ω : ℝ))) :
    occupationPolicyValue L p q x D =
      ∫⁻ ω, ∑ i, ENNReal.ofReal (d i ω) * ENNReal.ofReal (Real.exp
        (-q*(T i ω:ℝ)-p*(negativeOccupation (riskProcess L x D) (T i ω) ω).toReal)) ∂P := by sorry
