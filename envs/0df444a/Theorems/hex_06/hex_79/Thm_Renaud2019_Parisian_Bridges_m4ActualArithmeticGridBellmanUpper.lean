-- Prove2me | Theorems.hex_06.hex_79.Thm_Renaud2019_Parisian_Bridges_m4ActualArithmeticGridBellmanUpper
-- name    : Renaud2019.Parisian.Bridges.m4ActualArithmeticGridBellmanUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:04:08.663219+00:00
-- url     : https://prove2.me/theorems/06797ae3-2de8-550b-bf2b-fdfcacbbb218
-- title:
--   Actual arithmetic grid bellman upper
-- statement:
--   Apply finite-grid Bellman upper bounds to the exact reserves and occupation discounts of a finite Parisian strategy. The grid start and all current actions may depend on the stopped history.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_f2.hex_b9.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryHistoryBellmanUpper
import Theorems.hex_55.hex_ea.Thm_Renaud2019_Parisian_Bridges_m4RightContinuousStoppedSampling
import Theorems.hex_10.hex_ec.Thm_Renaud2019_Parisian_Bridges_m4ActualPolicyProgressiveDiscount
import Theorems.hex_05.hex_f7.Thm_Renaud2019_Parisian_Bridges_m4SingleStepKillingKernel
import Theorems.hex_87.hex_56.Thm_Renaud2019_Parisian_Bridges_m4ArithmeticGridReserveLocal
import Theorems.hex_14.hex_e7.Thm_Renaud2019_Parisian_Bridges_m4NoDividendGridIntervalDiscount
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section
set_option autoImplicit false

/-- Apply finite-grid Bellman upper bounds to the exact reserves and
occupation discounts of a finite Parisian strategy. The grid start and
all current actions may depend on the stopped history. -/

theorem Renaud2019.Parisian.Bridges.m4ActualArithmeticGridBellmanUpper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hp : 0 ≤ p) (h : ℝ≥0) (hh : 0 < h)
    (n : ℕ) (s : Ω → ℝ≥0) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (d : Fin n → Ω → ℝ) (hd : ∀ i : Fin n, Measurable[(hS i).measurableSpace] (d i))
    (hf : ∀ i ω, 0 ≤ d i ω)
    (V : ℕ → ℝ → ℝ≥0∞) (hV : ∀ i, Measurable (V i) ∧ Monotone (V i))
    (hBell : ∀ i < n, ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) h ω).toReal)) *
          V (i+1) (z-a+L.X h ω) ∂P) ≤ V i z) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
    let U := riskProcess L x D
    let W (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
    IsParisianPolicy L x D →
    (∀ i : Fin n, ∀ ω, d i ω ≤ max 0 (U (g i ω) ω)) →
    (∫⁻ ω, ∑ i : Fin n, (E.indicator (W (g i ω)) ω)*ENNReal.ofReal (d i ω) ∂P) ≤
      ∫⁻ ω, (if ω ∈ E then W (s ω) ω else 0) * V 0 (x+L.X (s ω) ω) ∂P := by sorry
