-- Prove2me | Theorems.hex_35.hex_a1.Thm_Kyprianou_Ch10_ProgenyClock_actual_encoded_reverse_population_ae_measurable
-- name    : Kyprianou.Ch10.ProgenyClock.actual_encoded_reverse_population_ae_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:21:38.012262+00:00
-- url     : https://prove2.me/theorems/35a1f251-536f-57e9-90ce-ac420a4ad3da
-- title:
--   The entire actual encoded reverse population is almost surely measurable
-- statement:
--   Common versions of its original population paths and actual inverse occupation clock give one measurable encoded path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.actual_encoded_reverse_population_ae_measurable {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    AEMeasurable (fun w t => encodeKilled (lampertiReverse Y w t)) (Y.law x) := by sorry
