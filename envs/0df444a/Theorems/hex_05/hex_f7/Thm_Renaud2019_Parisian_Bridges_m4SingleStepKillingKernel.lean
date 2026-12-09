-- Prove2me | Theorems.hex_05.hex_f7.Thm_Renaud2019_Parisian_Bridges_m4SingleStepKillingKernel
-- name    : Renaud2019.Parisian.Bridges.m4SingleStepKillingKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:16:47.984695+00:00
-- url     : https://prove2.me/theorems/05f7aaa4-8fbc-5c19-b2b4-1b13b5de2e78
-- title:
--   Measurable one-step Parisian kernel
-- statement:
--   Use jointly measurable path evaluation to integrate the negative occupation. Raising the reserve reduces the occupation penalty and increases the continuation value.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A fixed dividend-free interval has a measurable continuation payoff on
coordinate path space. With a monotone continuation value, the payoff is
monotone in the post-payment reserve. -/

theorem Renaud2019.Parisian.Bridges.m4SingleStepKillingKernel (h : ℝ≥0) (p q : ℝ) (hp : 0 ≤ p) (V : ℝ → ℝ≥0∞)
    (hV : Monotone V) (hVm : Measurable V) :
    ∃ G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ f, Monotone (fun z => G (z,f))) ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ x : ℝ, G (x,f) = ENNReal.ofReal
          (Real.exp (-q*(h:ℝ)-p*(negativeOccupation (fun s (_ : Unit) => x+f s) h ()).toReal))
          * V (x+f h) := by sorry
