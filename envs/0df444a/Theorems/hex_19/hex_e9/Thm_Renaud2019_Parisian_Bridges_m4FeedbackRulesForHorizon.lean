-- Prove2me | Theorems.hex_19.hex_e9.Thm_Renaud2019_Parisian_Bridges_m4FeedbackRulesForHorizon
-- name    : Renaud2019.Parisian.Bridges.m4FeedbackRulesForHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:52:40.998991+00:00
-- url     : https://prove2.me/theorems/19e9f9f7-ef07-5812-9d38-a282a24c239a
-- title:
--   Feedback rules for horizon
-- statement:
--   Select funded measurable ε-optimal Markov actions for each date of an exact finite Parisian grid Bellman recursion.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_7f.hex_5a.Thm_Renaud2019_Parisian_Bridges_m4RationalFeedbackSelection
import Theorems.hex_f3.hex_dc.Thm_Renaud2019_Parisian_Bridges_m4GridContinuationKernel
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Select funded measurable ε-optimal Markov actions for each date of
an exact finite Parisian grid Bellman recursion. -/

theorem Renaud2019.Parisian.Bridges.m4FeedbackRulesForHorizon {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (h : ℝ≥0) (p q : ℝ) (hp : 0 ≤ p) (n : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (V : ℕ → ℝ → ℝ≥0∞)
    (hV : ∀ i, Measurable (V i) ∧ Monotone (V i) ∧ ∀ x, V i x ≠ ⊤) :
    let C (i : ℕ) (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (i+1) (z+L.X h ω) ∂P
    (∀ i < n, ∀ x, V i x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C i (x-d)) →
    ∃ a : ℕ → ℝ → ℝ, (∀ i, Measurable (a i)) ∧ (∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) ∧
      ∀ i < n, ∀ z, V i z ≤ ENNReal.ofReal (a i z)+C i (z-a i z)+ε := by sorry
