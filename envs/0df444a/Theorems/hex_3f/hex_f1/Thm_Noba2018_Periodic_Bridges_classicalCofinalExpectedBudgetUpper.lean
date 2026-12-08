-- Prove2me | Theorems.hex_3f.hex_f1.Thm_Noba2018_Periodic_Bridges_classicalCofinalExpectedBudgetUpper
-- name    : Noba2018.Periodic.Bridges.classicalCofinalExpectedBudgetUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:25:47.199919+00:00
-- url     : https://prove2.me/theorems/3ff1d5f1-e084-55b7-9a4d-8c97e17b792d
-- title:
--   Classical upper verification from cofinal bounded stopped budgets without a finite mean
-- statement:
--   Center each terminal-plus-cash expectation, invoke the actual cofinal source residual, and exhaust the original dividend integral.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_1e.hex_7e.Thm_AvramDividend_Classical_avram_sweep16_20261106_original_cofinal_source_residual_implies_full_cash
import Theorems.hex_b7.hex_7e.Thm_AvramDividend_Classical_avram_p4_f_assembly_expected_budget_witness_of_original_L1
import Theorems.hex_5c.hex_d0.Thm_AvramDividend_Classical_avram_wave6_10_original_dividendValue_eq_iSup_natural_ruin_stopped

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

/-- Bounded-localizer expected cash plus terminal budgets imply the
unrestricted classical dividend upper bound on the same probability
space. No first moment or Standing is required by this consumer. -/

theorem Noba2018.Periodic.Bridges.classicalCofinalExpectedBudgetUpper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth :
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 w (Ioi 0)) ∧
      (X.BoundedVariation → ContDiffOn ℝ 1 w (Ioi 0)))
    (hw_gen : ∀ y > 0, X.GeneratorIntegrable w y ∧
      X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y > 0, 1 ≤ deriv w y)
    (hCofinalBudget : ∀ x ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ, IsAdmissible X x D →
      ∃ S : ℕ → Ω → ℝ≥0∞,
        (∀ k, IsStoppingTime 𝓕.rightCont (S k)) ∧
        (∀ ω, Monotone (fun k => S k ω)) ∧
        (∀ ω, (⨆ k : ℕ, S k ω) = ⊤) ∧
        ∀ n k : ℕ,
          let τ := fun ω => (min (min (ruinTime X x D ω) (n : ℝ≥0∞)) (S k ω)).toNNReal
          let W := fun ω => if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (τ ω) ω - rightLimit D (τ ω) ω
            else riskProcess X x D (τ ω) ω
          let Cash := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
            ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
          let Term := fun ω => Real.exp (-(q * (τ ω : ℝ))) * w (W ω)
          Integrable Term P ∧ Integrable Cash P ∧
            (∫ ω, Term ω + Cash ω ∂P) ≤ w x) :
    ∀ x ≥ 0, valueFunction X q x ≤ ENNReal.ofReal (w x) := by sorry
