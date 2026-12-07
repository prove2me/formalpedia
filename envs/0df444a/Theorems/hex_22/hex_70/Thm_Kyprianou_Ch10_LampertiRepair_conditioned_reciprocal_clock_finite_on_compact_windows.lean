-- Prove2me | Theorems.hex_22.hex_70.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_reciprocal_clock_finite_on_compact_windows
-- name    : Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_clock_finite_on_compact_windows
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:20:00.106286+00:00
-- url     : https://prove2.me/theorems/2270a84f-00d2-58a0-ab08-0da463abbc62
-- title:
--   A bounded reciprocal moment gives finite reciprocal clocks at every finite time
-- statement:
--   Tonelli gives a finite integral on each integer window. Intersect those countably many full-measure events and use clock monotonicity at all other times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_clock_finite_on_compact_windows {Ω : Type} [MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hX : Measurable (fun z : Time × Ω => X z.1 z.2))
    (B : Mass) (hB : B ≠ ⊤)
    (hMom : ∀ t : Time, 0 < t → (∫⁻ w, Clock.positiveReciprocal (X t w) ∂Q) ≤ B) :
    ∀ᵐ w ∂Q, ∀ t : Time, Clock.reciprocal X w t ≠ ⊤ := by sorry
