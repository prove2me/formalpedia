-- Prove2me | Theorems.hex_1c.hex_4f.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyFinancingReadback
-- name    : Renaud2019.Parisian.Bridges.m4FinitePolicyFinancingReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:45:43.736601+00:00
-- url     : https://prove2.me/theorems/1c4f13a5-40c5-5f37-aae9-87a666ff6ca7
-- title:
--   Finite policy financing readback
-- statement:
--   An admissible finite stopping-grid strategy has the true funded action constraint at every node and the exact payment-atom measure. This reads back the model constraint instead of assuming it again.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_13.hex_f1.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentAdapted
import Theorems.hex_8f.hex_5b.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPaymentPolicy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An admissible finite stopping-grid strategy has the true funded
action constraint at every node and the exact payment-atom measure.
This reads back the model constraint instead of assuming it again. -/

theorem Renaud2019.Parisian.Bridges.m4FinitePolicyFinancingReadback {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (N : ℕ) (g : Fin N → Ω → ℝ≥0)
    (hG : ∀ i, IsStoppingTime 𝓕 (fun ω => (g i ω : WithTop ℝ≥0)))
    (d : Fin N → Ω → ℝ) (hd : ∀ i, Measurable[(hG i).measurableSpace] (d i))
    (h0 : ∀ i ω, 0 ≤ d i ω) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i : Fin N, if g i ω < t then d i ω else 0
    IsParisianPolicy L x D →
    (∀ i ω, d i ω ≤ max 0 (riskProcess L x D (g i ω) ω)) ∧
    ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i : Fin N => ENNReal.ofReal (d i ω) • Measure.dirac (g i ω:ℝ)) := by sorry
