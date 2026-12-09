-- Prove2me | Theorems.hex_0b.hex_53.Thm_Renaud2019_Parisian_Bridges_verificationOfFiniteBudget
-- name    : Renaud2019.Parisian.Bridges.verificationOfFiniteBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:47:32.971214+00:00
-- url     : https://prove2.me/theorems/0b537683-ab25-50cf-94d5-ead846267d97
-- title:
--   Parisian verification from finite-horizon cash budgets
-- statement:
--   A candidate attained by an admissible policy is optimal when every competing policy satisfies the occupation-discounted finite-horizon dividend budget and its finite-horizon cash integrals are measurable.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.verificationOfFiniteBudget {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (f : ℝ → ℝ) (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hD : RealisesValue L p q f D)
    (hclock : ∀ x D', IsParisianPolicy L x D' →
      clockPolicyValue L p q x D' = occupationPolicyValue L p q x D')
    (hfinite : ∀ (x : ℝ) (D' : ℝ≥0 → Ω → ℝ), IsParisianPolicy L x D' →
      let h (n : ℕ) (ω : Ω) :=
        ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (Real.exp (-q*t-p*
            (negativeOccupation (riskProcess L x D') t.toNNReal ω).toReal))
          ∂dividendMeasure D' ω
      (∀ n, AEMeasurable (h n) P) ∧ (∀ n, (∫⁻ ω, h n ω ∂P) ≤ ENNReal.ofReal (f x))) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by sorry
