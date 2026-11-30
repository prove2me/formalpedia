-- Prove2me | Theorems.hex_05.hex_a5.Thm_Kyprianou_Ch05_levyDiscountedHitDecayV1
-- name    : Kyprianou.Ch05.levyDiscountedHitDecayV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:02:23.355892+00:00
-- url     : https://prove2.me/theorems/05a516e1-017e-431e-bbc7-6f4137af2c29
-- title:
--   Discounted hitting mean decays at spatial infinity from compact range tightness
-- statement:
--   Tightness of each compact-time range and the finite-horizon payoff estimate imply that the discounted hitting mean tends to zero at spatial infinity.
-- source:
--   Bretagnolle (1971), Theorem 3; Kyprianou (2006), Exercise 5.9

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyDiscountedHitDecayV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (H : ℝ → ℝ≥0∞)
    (hH : ∀ x, H x = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (hTight : ∀ (T : ℝ≥0) (ε : ℝ≥0∞), 0 < ε →
      ∃ (R : ℝ) (B : Set Ω), 0 ≤ R ∧ MeasurableSet B ∧ P B < ε ∧
        (∀ᵐ w ∂P, w ∉ B → ∀ t ∈ Icc 0 T, |X t w| ≤ R)) :
    ∀ a : ℝ, 0 < a → ∃ R : ℝ, ∀ x : ℝ, R < |x| → H x < ENNReal.ofReal a := by sorry
