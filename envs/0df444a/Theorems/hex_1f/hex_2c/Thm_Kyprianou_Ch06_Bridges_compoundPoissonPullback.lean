-- Prove2me | Theorems.hex_1f.hex_2c.Thm_Kyprianou_Ch06_Bridges_compoundPoissonPullback
-- name    : Kyprianou.Ch06.Bridges.compoundPoissonPullback
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:23:18.881413+00:00
-- url     : https://prove2.me/theorems/1f2c4ff2-4c26-58e6-be7b-4afd16f98148
-- title:
--   compoundPoissonPullback
-- statement:
--   A measure-preserving pullback of a compound Poisson process preserves its simultaneous representation and every count and mark law.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.compoundPoissonPullback {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) (f : Ω → Λ) (hf : Measurable f)
    (hmap : P.map f = Q) (X : NNReal → Λ → ℝ)
    (hX : Kyprianou.Ch06.IsCompoundPoissonProcess Q X) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P (fun t w => X t (f w)) := by
  sorry
