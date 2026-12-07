-- Prove2me | Theorems.hex_01.hex_57.Thm_Kyprianou_Ch10_LampertiRepair_population_laplace_equals_real_mean
-- name    : Kyprianou.Ch10.LampertiRepair.population_laplace_equals_real_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:06:00.518908+00:00
-- url     : https://prove2.me/theorems/01570e9e-6de9-5b73-8bef-34617fa8ed71
-- title:
--   The extended population Laplace transform is the real kernel integral
-- statement:
--   The actual kernel is bounded by one, so converting through the real integral loses no mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.population_laplace_equals_real_mean {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t q : Time) :
    laplace Y x t q = ENNReal.ofReal (∫ w, (expNegMass q (Y.process t w)).toReal ∂Y.law x) := by sorry
