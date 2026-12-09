-- Prove2me | Theorems.hex_0f.hex_41.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridValueBound
-- name    : Renaud2019.Parisian.Bridges.m4FiniteGridValueBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:08:06.473965+00:00
-- url     : https://prove2.me/theorems/0f417dfb-19fc-518f-8771-98033b1677e4
-- title:
--   Finite grid value bound
-- statement:
--   Turn the finite-grid Bellman inequality into a bound for the actual occupation objective, with the exact prefix factor available at the grid start. The eligible-event cut is optional (take univ for ordinary grids).
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_06.hex_79.Thm_Renaud2019_Parisian_Bridges_m4ActualArithmeticGridBellmanUpper
import Theorems.hex_1c.hex_4f.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyFinancingReadback
import Theorems.hex_31.hex_8b.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyAtomicCash
import Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option autoImplicit false

/-- Turn the finite-grid Bellman inequality into a bound for the actual
occupation objective, with the exact prefix factor available at the grid
start. The eligible-event cut is optional (take univ for ordinary grids). -/

theorem Renaud2019.Parisian.Bridges.m4FiniteGridValueBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x p q : ℝ) (hp : 0 ≤ p) (h : ℝ≥0) (hh : 0 < h) (n : ℕ)
    (s : Ω → ℝ≥0) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (d : Fin n → Ω → ℝ) (hd : ∀ i : Fin n, Measurable[(hS i).measurableSpace] (d i))
    (hf : ∀ i ω, 0 ≤ d i ω) (hoff : ∀ i ω, ω ∉ E → d i ω = 0)
    (hZero : ∀ ω ∈ E, x+L.X (s ω) ω = 0)
    (V : ℕ → ℝ → ℝ≥0∞) (hV : ∀ i, Measurable (V i) ∧ Monotone (V i))
    (hBell : ∀ i < n, ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) h ω).toReal)) *
          V (i+1) (z-a+L.X h ω) ∂P) ≤ V i z) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
    IsParisianPolicy L x D →
    occupationPolicyValue L p q x D ≤
      (∫⁻ ω, if ω ∈ E then ENNReal.ofReal (Real.exp (-q*(s ω:ℝ)
        -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω).toReal)) else 0 ∂P) *
        V 0 0 := by sorry
