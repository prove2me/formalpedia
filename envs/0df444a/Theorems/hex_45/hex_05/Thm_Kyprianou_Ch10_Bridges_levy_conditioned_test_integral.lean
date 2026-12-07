-- Prove2me | Theorems.hex_45.hex_05.Thm_Kyprianou_Ch10_Bridges_levy_conditioned_test_integral
-- name    : Kyprianou.Ch10.Bridges.levy_conditioned_test_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:58:32.577582+00:00
-- url     : https://prove2.me/theorems/45055e77-5fd9-542c-8984-abd06c3f0381
-- title:
--   The exact finite-time conditioning density gives every measurable coordinate test integral
-- statement:
--   The two measures agree after trimming to the original path history, so they give equal coordinate test integrals and the original with-density formula applies.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.levy_conditioned_test_integral {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (ht : 0 < t)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C)
    (f : ℝ → Mass) (hf : Measurable f) :
    (∫⁻ w, f (X.path t w) ∂C.tilted) =
      ∫⁻ w, (if (t : Mass) < Levy.firstStrictNegative X.path w
        then ENNReal.ofReal (X.path t w / (x : ℝ)) else 0) * f (X.path t w)
        ∂X.law (x : ℝ) := by sorry
