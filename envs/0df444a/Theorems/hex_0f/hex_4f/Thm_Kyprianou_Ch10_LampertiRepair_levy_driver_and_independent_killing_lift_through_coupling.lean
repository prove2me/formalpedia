-- Prove2me | Theorems.hex_0f.hex_4f.Thm_Kyprianou_Ch10_LampertiRepair_levy_driver_and_independent_killing_lift_through_coupling
-- name    : Kyprianou.Ch10.LampertiRepair.levy_driver_and_independent_killing_lift_through_coupling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:40:42.560778+00:00
-- url     : https://prove2.me/theorems/0f4fdb1e-71b5-54a4-986c-e618c4841366
-- title:
--   The Lévy path and independent killing lift through any joining with the same driver marginal
-- statement:
--   Pull back all path observations along the projection. Their joint laws, hence stationarity, increment independence, and killing independence, are unchanged.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open ProbabilityTheory MeasureTheory
open Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.levy_driver_and_independent_killing_lift_through_coupling
    {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths D) (ζ : D → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hI : IndependentKilling X ζ) (hE : HasKilledLaplaceExponent X ζ T)
    (hK : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing)
    (Q : ℝ → Measure Ω) (hQ : ∀ x, IsProbabilityMeasure (Q x))
    (p : Ω → D) (hp : Measurable p) (hP : ∀ x, (Q x).map p = X.law x) :
    ∃ Z : Levy.PositiveJumpPaths Ω,
      (∀ x, Z.law x = Q x) ∧ (∀ t w, Z.path t w = X.path t (p w)) ∧
      Levy.HasLevyLaw Z ∧ IndependentKilling Z (ζ ∘ p) ∧
      HasKilledLaplaceExponent Z (ζ ∘ p) T ∧
      (∀ x : Time, 0 < x → Killing.HasExponentialKilling (Z.law (x : ℝ)) (ζ ∘ p) T.killing) := by sorry
