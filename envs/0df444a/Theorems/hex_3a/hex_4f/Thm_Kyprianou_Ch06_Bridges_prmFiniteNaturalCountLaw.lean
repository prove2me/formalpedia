-- Prove2me | Theorems.hex_3a.hex_4f.Thm_Kyprianou_Ch06_Bridges_prmFiniteNaturalCountLaw
-- name    : Kyprianou.Ch06.Bridges.prmFiniteNaturalCountLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:54:26.316055+00:00
-- url     : https://prove2.me/theorems/3a4f1998-3f12-53db-b838-8ed2f7a69936
-- title:
--   prmFiniteNaturalCountLaw
-- statement:
--   For each finite-intensity measurable set, the natural-valued floor of the Chapter 2 count is measurable and has the correct Poisson law.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.prmFiniteNaturalCountLaw
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (R : Ω → Measure E)
    (h : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m R)
    (A : Set E) (hA : MeasurableSet A) (hfin : m A < ⊤) :
    Measurable (fun w => Nat.floor (R w A).toReal) ∧
      P.map (fun w => Nat.floor (R w A).toReal) = poissonMeasure (m A).toNNReal := by
  sorry
