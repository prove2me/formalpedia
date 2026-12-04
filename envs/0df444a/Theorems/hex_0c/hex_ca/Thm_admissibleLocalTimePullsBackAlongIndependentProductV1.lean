-- Prove2me | Theorems.hex_0c.hex_ca.Thm_admissibleLocalTimePullsBackAlongIndependentProductV1
-- name    : admissibleLocalTimePullsBackAlongIndependentProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:50:47.376416+00:00
-- url     : https://prove2.me/theorems/0cca8efe-e8c7-5f4c-b2e9-6e8e9de21e9d
-- title:
--   Admissible maximum local time survives independent product extension
-- statement:
--   The original admissible maximum local time remains admissible when pulled back to an independent probability extension with the projected filtration.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, marked regeneration

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem admissibleLocalTimePullsBackAlongIndependentProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (mu : Measure E) [IsProbabilityMeasure mu] (e₀ : E)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → Real) (L : NNReal → Ω → NNReal)
    (h : IsAdmissibleLocalTimeAtMaximum P F X L) :
    IsAdmissibleLocalTimeAtMaximum (P.prod mu) (fun t => (F t).comap Prod.fst)
      (fun t z => X t z.1) (fun t z => L t z.1) := by sorry
