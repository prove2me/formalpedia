-- Prove2me | Theorems.hex_0d.hex_e1.Thm_Renaud2019_Parisian_Bridges_m4MaskStoppedGridPayments
-- name    : Renaud2019.Parisian.Bridges.m4MaskStoppedGridPayments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:13:30.613346+00:00
-- url     : https://prove2.me/theorems/0de19a47-850f-5df7-8d3c-feb400a60d25
-- title:
--   Mask stopped grid payments
-- statement:
--   Turn off all delayed-grid dividends on the event that the capped recovery time did not recover. The event is available in each node's stopped history, not required to be available before recovery.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_8f.hex_5b.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPaymentPolicy
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Turn off all delayed-grid dividends on the event that the capped
recovery time did not recover. The event is available in each node's
stopped history, not required to be available before recovery. -/

theorem Renaud2019.Parisian.Bridges.m4MaskStoppedGridPayments {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (n : ℕ) (T : Fin n → Ω → ℝ≥0∞)
    (hT : ∀ i, IsStoppingTime 𝓕 (fun ω => (T i ω : WithTop ℝ≥0)))
    (d : Fin n → Ω → ℝ) (hd : ∀ i, Measurable[(hT i).measurableSpace] (d i))
    (hd0 : ∀ i ω, 0 ≤ d i ω) (E : Set Ω)
    (hE : ∀ i, MeasurableSet[(hT i).measurableSpace] E)
    (hF : ∀ (t : ℝ≥0) ω, ω ∈ E → (∑ i, if T i ω = (t:ℝ≥0∞) then d i ω else 0) ≤
      max 0 (x+L.X t ω-(∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0))) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then E.indicator (d i) ω else 0
    IsParisianPolicy L x D ∧
      ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) = Measure.sum (fun i =>
        if T i ω < ⊤ then ENNReal.ofReal (E.indicator (d i) ω) • Measure.dirac (T i ω).toReal else 0) := by sorry
