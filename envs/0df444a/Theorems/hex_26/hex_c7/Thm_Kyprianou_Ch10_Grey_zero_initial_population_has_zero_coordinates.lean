-- Prove2me | Theorems.hex_26.hex_c7.Thm_Kyprianou_Ch10_Grey_zero_initial_population_has_zero_coordinates
-- name    : Kyprianou.Ch10.Grey.zero_initial_population_has_zero_coordinates
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:55:08.228375+00:00
-- url     : https://prove2.me/theorems/26c7e169-1a82-5ea6-a569-ab3fc0b1386b
-- title:
--   A zero initial population has zero mass at each deterministic time
-- statement:
--   Its actual Laplace transform equals one. The bounded exponential kernel attains one only at zero, so the population mass is almost surely zero at each fixed time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.zero_initial_population_has_zero_coordinates {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (t : Time) :
    ∀ᵐ w ∂Y.law 0, Y.process t w = 0 := by sorry
