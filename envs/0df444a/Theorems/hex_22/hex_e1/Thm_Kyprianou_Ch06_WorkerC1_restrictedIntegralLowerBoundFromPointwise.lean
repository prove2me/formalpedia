-- Prove2me | Theorems.hex_22.hex_e1.Thm_Kyprianou_Ch06_WorkerC1_restrictedIntegralLowerBoundFromPointwise
-- name    : Kyprianou.Ch06.WorkerC1.restrictedIntegralLowerBoundFromPointwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:19:40.69317+00:00
-- url     : https://prove2.me/theorems/22e17d37-af43-52df-9b94-4030e775f591
-- title:
--   Restricted integral lower bound pointwise
-- statement:
--   For 93e42cef Conj3: pointwise c<=f gives c*P(E)<=integral. V2 with everywhere hypothesis to avoid ae-form issue.
-- source:
--   Kyprianou Ch.6 regular Conj3 lower measure V2; board M16. Small file, no monolith.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.restrictedIntegralLowerBoundFromPointwise {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (f : Omega → Real) (c : Real) (E : Set Omega) (hf : Integrable f P) (hfc : ∀ w, c ≤ f w) : c * P.real E ≤ ∫ w in E, f w ∂P := by sorry
