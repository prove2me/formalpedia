-- Prove2me | Theorems.hex_06.hex_a8.Thm_Kyprianou_Ch10_LampertiRepair_actual_raw_levy_exponential_history_factor
-- name    : Kyprianou.Ch10.LampertiRepair.actual_raw_levy_exponential_history_factor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:42:11.490951+00:00
-- url     : https://prove2.me/theorems/06a8c5ae-35cf-52af-ae8d-27622ca1b513
-- title:
--   Raw Lévy exponentials factor through an increment on every original history event
-- statement:
--   Use true stationary independent increments and the tested prefix event; keep the exact original path and law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_raw_levy_exponential_history_factor {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : ℝ) (s d q : Time) (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap
       (fun w (r : {a : Time // a ≤ s}) => X.path r.1 w) inferInstance] A) :
    let E (a : ℝ) := ENNReal.ofReal (Real.exp (-((q : ℝ)*a)))
    (∫⁻ w in A, E (X.path (s+d) w) ∂X.law x) =
      (∫⁻ w in A, E (X.path s w) ∂X.law x) *
        (∫⁻ w, E (X.path d w) ∂X.law 0) := by sorry
