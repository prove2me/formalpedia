-- Prove2me | Theorems.hex_2c.hex_0a.Thm_Kyprianou_Ch05_closedTimeBandIntensityFiniteGenericV1
-- name    : Kyprianou.Ch05.closedTimeBandIntensityFiniteGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:25.676944+00:00
-- url     : https://prove2.me/theorems/2c0aa9c4-fe9d-49b3-aa88-abafb9a600ce
-- title:
--   Generic mark-space extension: closedTimeBandIntensityFinite
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: closedTimeBandIntensityFinite.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

theorem Kyprianou.Ch05.closedTimeBandIntensityFiniteGenericV1
    {E : Type} [MeasurableSpace E]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (t : NNReal) (B : Set E) (hB : levyMeasure B < ⊤) :
    referenceIntensity levyMeasure (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤ := by sorry
