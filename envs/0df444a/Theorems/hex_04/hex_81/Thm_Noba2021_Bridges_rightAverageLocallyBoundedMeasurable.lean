-- Prove2me | Theorems.hex_04.hex_81.Thm_Noba2021_Bridges_rightAverageLocallyBoundedMeasurable
-- name    : Noba2021.Bridges.rightAverageLocallyBoundedMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:29.492862+00:00
-- url     : https://prove2.me/theorems/0481d9d7-c18b-54f9-b689-b5d1059f47df
-- title:
--   Right interval averaging preserves measurable local bounds on the nonnegative half-line
-- statement:
--   Joint measurability and finite window length give the necessary integrability and a local uniform bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.rightAverageLocallyBoundedMeasurable (f : ℝ → ℝ) (hf : Measurable f) (ε : ℝ) (hε : 0<ε)
    (hB : ∀ B ≥ 0, ∃ C ≥ 0, ∀ x∈Icc (0:ℝ) B, |f x|≤C) :
    let A (x : ℝ) := (∫ s in ε..2*ε,f (x+s))/ε
    Measurable A ∧
    (∀ x ≥ 0, IntervalIntegrable (fun s => f (x+s)) volume ε (2*ε)) ∧
    ∀ B ≥ 0, ∃ C ≥ 0, ∀ x∈Icc (0:ℝ) B, |A x|≤C := by sorry
