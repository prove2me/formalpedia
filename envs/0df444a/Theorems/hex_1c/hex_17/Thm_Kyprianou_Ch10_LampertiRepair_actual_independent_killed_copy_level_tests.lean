-- Prove2me | Theorems.hex_1c.hex_17.Thm_Kyprianou_Ch10_LampertiRepair_actual_independent_killed_copy_level_tests
-- name    : Kyprianou.Ch10.LampertiRepair.actual_independent_killed_copy_level_tests
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:49:16.112569+00:00
-- url     : https://prove2.me/theorems/1c17f878-af18-5fb2-97d4-aed1ae233e5c
-- title:
--   The genuine independently killed copy has its exponential test on each earlier history
-- statement:
--   On later survival the encoded earlier event is an original earlier path event. Factor killing and Lévy increments, then use the exact killed exponent at elapsed time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_independent_killed_copy_level_tests {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (s d q : Time) (B : Set ({r : Time // r ≤ s} → ℝ × ℝ)) (hB : MeasurableSet B) :
    let V (t : Time) (z : ξ) :=
      if (t : Mass) < ζ z then ((X.path t z,0) : ℝ × ℝ) else (0,1)
    let A := {z : ξ | (fun r : {r : Time // r ≤ s} => V r.1 z) ∈ B}
    let G (t : Time) (z : ξ) :=
      if (t : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path t z)) else 0
    (∫ z in A, G (s+d) z ∂X.law 0) =
      Real.exp ((d : ℝ) * Mechanism.psi T q) * ∫ z in A, G s z ∂X.law 0 := by sorry
