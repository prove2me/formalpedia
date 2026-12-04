-- Prove2me | Theorems.hex_24.hex_73.Thm_realLevyProcessPullsBackAlongIndependentProductV1
-- name    : realLevyProcessPullsBackAlongIndependentProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:50:47.807993+00:00
-- url     : https://prove2.me/theorems/247331d3-44b2-5f41-a4cb-9b02c4405e0e
-- title:
--   Lévy process survives independent product extension
-- statement:
--   The pullback of a real Lévy process to a product probability space satisfies the same original Lévy process definition.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, marked regeneration

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem realLevyProcessPullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu]
    (X : NNReal → Ω → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess (P.prod mu) (fun t z => X t z.1) := by sorry
