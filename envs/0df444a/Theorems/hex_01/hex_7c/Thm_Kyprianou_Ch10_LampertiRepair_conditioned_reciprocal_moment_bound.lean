-- Prove2me | Theorems.hex_01.hex_7c.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_reciprocal_moment_bound
-- name    : Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_moment_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:21:53.739813+00:00
-- url     : https://prove2.me/theorems/017c8d92-95d4-55ce-9298-59c417b3dfb3
-- title:
--   The actual Lévy density bounds the reciprocal moment
-- statement:
--   Apply the finite-history density to the positive reciprocal test. The state cancels on positive survival, leaving a bound of one over initial mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_moment_bound
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (hx : 0 < x) (ht : 0 < t)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) :
    (∫⁻ w, Clock.positiveReciprocal (X.path t w) ∂C.tilted) ≤ ENNReal.ofReal ((x : ℝ)⁻¹) := by sorry
