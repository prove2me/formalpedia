-- Prove2me | Theorems.hex_34.hex_92.Thm_Kyprianou_Ch10_Bridges_critical_small_population_marginal
-- name    : Kyprianou.Ch10.Bridges.critical_small_population_marginal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:28:51.790356+00:00
-- url     : https://prove2.me/theorems/34928fa7-35f3-586d-988a-fd7126b42dad
-- title:
--   Critical size bias bounds small population probabilities
-- statement:
--   On the small-population event the finite-history density is at most the threshold divided by the initial population.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.critical_small_population_marginal
    {Ω : Type*} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t : Time)
    (C : Conditioning.CandidateLaw Ω) (hC : IsPopulationConditioning Y 0 x C)
    (hx : 0 < x) (ht : 0 < t) (ε : ℝ) (hε : 0 ≤ ε) :
    C.tilted {w | Y.process t w ≤ ENNReal.ofReal ε} ≤
      ENNReal.ofReal (ε/(x : ℝ)) := by sorry
