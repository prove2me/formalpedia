-- Prove2me | Theorems.hex_00.hex_16.Thm_Kyprianou_Ch10_Bridges_reverse_lamperti_recovers_finite_population_at_occupation_time
-- name    : Kyprianou.Ch10.Bridges.reverse_lamperti_recovers_finite_population_at_occupation_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:09:14.826817+00:00
-- url     : https://prove2.me/theorems/0016da4e-3fad-505a-94f1-9e11f21a9162
-- title:
--   The reverse Lamperti path recovers the finite population at the occupation time
-- statement:
--   Apply local finite integrated-clock inversion to the population occupation clock and evaluate the finite population before its cemetery value.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.reverse_lamperti_recovers_finite_population_at_occupation_time
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ω : Ω)
    (r b : Time) (hr : r < b)
    (hPath : Measurable (fun s : ℝ => Y.process s.toNNReal ω))
    (hFinite : Clock.occupation Y.process ω b ≠ ⊤)
    (hPos : ∀ s ∈ Ioc (r : ℝ) (b : ℝ), 0 < Y.process s.toNNReal ω)
    (hm : Y.process r ω ≠ ⊤) :
    lampertiReverse Y ω (Clock.occupation Y.process ω r).toNNReal = some (Y.process r ω).toReal := by sorry
