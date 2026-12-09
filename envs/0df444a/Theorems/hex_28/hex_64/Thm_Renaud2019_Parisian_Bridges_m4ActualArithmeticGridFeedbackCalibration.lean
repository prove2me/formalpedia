-- Prove2me | Theorems.hex_28.hex_64.Thm_Renaud2019_Parisian_Bridges_m4ActualArithmeticGridFeedbackCalibration
-- name    : Renaud2019.Parisian.Bridges.m4ActualArithmeticGridFeedbackCalibration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:53:13.297773+00:00
-- url     : https://prove2.me/theorems/28642f6c-d63c-5fbb-8df3-ae1f6c0d5fbd
-- title:
--   Actual arithmetic grid feedback calibration
-- statement:
--   Exact lower calibration for a finite feedback strategy taking ε-maximising actions in the true Parisian one-interval Bellman kernel.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_c7.hex_40.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryHistoryBellmanEpsilonLower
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

/-- Exact lower calibration for a finite feedback strategy taking
ε-maximising actions in the true Parisian one-interval Bellman kernel. -/

theorem Renaud2019.Parisian.Bridges.m4ActualArithmeticGridFeedbackCalibration {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hp : 0 ≤ p) (h : ℝ≥0) (hh : 0 < h)
    (n : ℕ) (s : Ω → ℝ≥0) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (d : Fin n → Ω → ℝ) (hd : ∀ i : Fin n, Measurable[(hS i).measurableSpace] (d i))
    (V : ℕ → ℝ → ℝ≥0∞) (hV : ∀ i, Measurable (V i) ∧ Monotone (V i))
    (hq : 0 ≤ q) (ε : ℝ≥0∞) (hTerm : ∀ z, V n z = 0)
    (hBell : ∀ i : Fin n, ∀ ω, V i (x+L.X (s ω+(i:ℝ≥0)*h) ω-
      (∑ j : Fin n, if (j:ℕ) < (i:ℕ) then d j ω else 0)) ≤
      ENNReal.ofReal (d i ω) + (∫⁻ ξ, ENNReal.ofReal (Real.exp
        (-q*(h:ℝ)-p*(negativeOccupation (fun t η => x+L.X (s ω+(i:ℝ≥0)*h) ω-
          (∑ j : Fin n, if (j:ℕ) < (i:ℕ) then d j ω else 0)-d i ω+L.X t η) h ξ).toReal)) *
          V ((i:ℕ)+1) (x+L.X (s ω+(i:ℝ≥0)*h) ω-
            (∑ j : Fin n, if (j:ℕ) < (i:ℕ) then d j ω else 0)-d i ω+L.X h ξ) ∂P) + ε) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
    let U := riskProcess L x D
    let W (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
    IsParisianPolicy L x D →
    (∫⁻ ω, (if ω ∈ E then W (s ω) ω else 0) * V 0 (x+L.X (s ω) ω) ∂P) ≤
      (∫⁻ ω, ∑ i : Fin n, (E.indicator (W (g i ω)) ω)*ENNReal.ofReal (d i ω) ∂P) + (n:ℝ≥0∞)*ε := by sorry
