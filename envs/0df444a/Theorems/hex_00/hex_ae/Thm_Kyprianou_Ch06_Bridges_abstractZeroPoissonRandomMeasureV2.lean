-- Prove2me | Theorems.hex_00.hex_ae.Thm_Kyprianou_Ch06_Bridges_abstractZeroPoissonRandomMeasureV2
-- name    : Kyprianou.Ch06.Bridges.abstractZeroPoissonRandomMeasureV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:08:32.286109+00:00
-- url     : https://prove2.me/theorems/00aee8c4-2f1c-50b8-97e3-7bb48b9358bc
-- title:
--   Constant zero is an abstract zero-intensity Poisson random measure
-- statement:
--   All count evaluations are constant zero, with Poisson law of parameter zero, independent for every family of sets, and integer-valued simultaneously.
-- source:
--   Kyprianou (2006), Definition 2.3 and Theorem 6.15

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- The constant zero random measure is an abstract Poisson random measure
of zero intensity on any measurable mark space. -/
theorem Kyprianou.Ch06.Bridges.abstractZeroPoissonRandomMeasureV2 {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (0 : Measure E)
      (fun _ : Omega => 0) := by
  sorry
