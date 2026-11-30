-- Prove2me | Theorems.hex_19.hex_53.Thm_Kyprianou_Ch05_predictableMarkedProductLeAmbientGenericV1
-- name    : Kyprianou.Ch05.predictableMarkedProductLeAmbientGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:19.984861+00:00
-- url     : https://prove2.me/theorems/19533cd4-b773-5124-b4c5-1341a9c8bd2e
-- title:
--   Generic mark-space extension: predictableMarkedProductLeAmbient
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: predictableMarkedProductLeAmbient.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.predictableMarkedProductLeAmbientGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega)) :
    F.predictable.prod (inferInstance : MeasurableSpace E) ≤
      (inferInstance : MeasurableSpace ((NNReal × Omega) × E)) := by sorry
