-- Prove2me | Theorems.hex_1e.hex_17.Thm_Noba2021_Bridges_finiteStoppingEventMeasurable
-- name    : Noba2021.Bridges.finiteStoppingEventMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:59:42.90726+00:00
-- url     : https://prove2.me/theorems/1e17da34-95a8-5183-81c3-1cd7f8850c1f
-- title:
--   Finiteness event of an extended stopping time is measurable
-- statement:
--   Write the finite event as the countable union of bounded-time events.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteStoppingEventMeasurable {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    MeasurableSet {ω | τ ω ≠ ⊤} := by sorry
