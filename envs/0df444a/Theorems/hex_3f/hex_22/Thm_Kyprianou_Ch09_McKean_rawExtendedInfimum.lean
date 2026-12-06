-- Prove2me | Theorems.hex_3f.hex_22.Thm_Kyprianou_Ch09_McKean_rawExtendedInfimum
-- name    : Kyprianou.Ch09.McKean.rawExtendedInfimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:47.52762+00:00
-- url     : https://prove2.me/theorems/3f227920-61d4-597b-b2d7-95a536fdbbcd
-- title:
--   Measurable running infimum on raw paths at finite or infinite horizons
-- statement:
--   There is a measurable function of the coordinate path and inclusive horizon that agrees with the actual running infimum on right-continuous paths with bounded-below observations. Its infinite-horizon branch agrees when the whole infimum is finite.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Theorems.hex_97.hex_0a.Thm_Kyprianou_Ch08_StageB_rawPathInclusiveDepthObservable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A measurable raw-path observable for actual running infima at any
finite or infinite horizon, on right-continuous paths for which the
indicated infimum is finite. The infinite horizon uses natural horizons. -/

theorem Kyprianou.Ch09.McKean.rawExtendedInfimum : ∃ J : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ, Measurable J ∧
    ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
      ∀ R : WithTop ℝ≥0, BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) →
      J (f,R) = sInf (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) := by sorry
