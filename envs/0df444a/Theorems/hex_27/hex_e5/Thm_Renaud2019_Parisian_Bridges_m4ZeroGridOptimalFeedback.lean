-- Prove2me | Theorems.hex_27.hex_e5.Thm_Renaud2019_Parisian_Bridges_m4ZeroGridOptimalFeedback
-- name    : Renaud2019.Parisian.Bridges.m4ZeroGridOptimalFeedback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:00:18.529735+00:00
-- url     : https://prove2.me/theorems/27e5c3e5-bc4d-589d-b52e-806137a8b584
-- title:
--   Zero grid optimal feedback
-- statement:
--   At reserve zero, some funded path-measurable feedback grid strategy achieves the finite grid Bellman value up to n*ε. Its precise chosen path functional can subsequently be delayed to recovery.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_19.hex_e9.Thm_Renaud2019_Parisian_Bridges_m4FeedbackRulesForHorizon
import Theorems.hex_28.hex_64.Thm_Renaud2019_Parisian_Bridges_m4ActualArithmeticGridFeedbackCalibration
import Theorems.hex_b2.hex_c8.Thm_Renaud2019_Parisian_Bridges_m4TransportFeedbackGridPolicy
import Theorems.hex_2e.hex_2b.Thm_Renaud2019_Parisian_Bridges_m4OrderedFiniteGridSums
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- At reserve zero, some funded path-measurable feedback grid strategy
achieves the finite grid Bellman value up to n*ε. Its precise chosen
path functional can subsequently be delayed to recovery. -/

theorem Renaud2019.Parisian.Bridges.m4ZeroGridOptimalFeedback {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (h : ℝ≥0) (hh : 0 < h) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (V : ℕ → ℝ → ℝ≥0∞)
    (hV : ∀ i, Measurable (V i) ∧ Monotone (V i) ∧ ∀ x, V i x ≠ ⊤) (hTerm : ∀ z, V n z = 0) :
    let C (i : ℕ) (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (i+1) (z+L.X h ω) ∂P
    (∀ i < n, ∀ x, V i x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C i (x-d)) →
    ∃ a : ℕ → ℝ → ℝ, (∀ i, Measurable (a i)) ∧ (∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) ∧
      let g (i : ℕ) := (i:ℝ≥0)*h
      let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i b => b+a i (f (g i)-b))
      let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (f (g i)-B f i)
      let D (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
      let v (f : ℝ≥0 → ℝ) := ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
        (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => f t-D t f) (g i) ()).toReal))
      V 0 0 ≤ (∫⁻ ω, v (fun t => L.X t ω) ∂P)+(n:ℝ≥0∞)*ε := by sorry
