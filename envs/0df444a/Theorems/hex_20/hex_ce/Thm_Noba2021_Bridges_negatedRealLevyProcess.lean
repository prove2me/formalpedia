-- Prove2me | Theorems.hex_20.hex_ce.Thm_Noba2021_Bridges_negatedRealLevyProcess
-- name    : Noba2021.Bridges.negatedRealLevyProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:48:13.117232+00:00
-- url     : https://prove2.me/theorems/20cedb22-acbc-5019-8a6e-812ceadce642
-- title:
--   Reflection preserves the real Lévy law
-- statement:
--   Negate the increments and each one-sided path limit.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.negatedRealLevyProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess P (fun t ω => -X t ω) := by sorry
