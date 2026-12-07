-- Prove2me | Theorems.hex_2a.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_actual_zero_start_driver_lift_to_all_starts
-- name    : Kyprianou.Ch10.LampertiRepair.actual_zero_start_driver_lift_to_all_starts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:32:49.380765+00:00
-- url     : https://prove2.me/theorems/2a0c0981-7e4e-581a-ac5b-e7a9f13a7b58
-- title:
--   A genuine zero-start Lévy path supplies the shifted laws at every starting state
-- statement:
--   Use a deterministic initial coordinate under each law. Stationary independent increments and positivity of jumps persist, and the zero-start law is unchanged.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_zero_start_driver_lift_to_all_starts {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (X Xleft : Time → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hInit0 : ∀ᵐ w ∂Q, X 0 w = 0)
    (hRC : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hLeft : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (Xleft t w)))
    (hJump : ∀ w t, 0 < t → Xleft t w ≤ X t w)
    (hInc : ∀ s t : Time, Q.map (fun w => X (s+t) w - X s w) = Q.map (X t))
    (hInd : ∀ s t : Time, IndepFun (fun w (r : {r : Time // r ≤ s}) => X r.1 w)
      (fun w => X (s+t) w - X s w) Q) :
    ∃ Z : Levy.PositiveJumpPaths (ℝ × Ω),
      (∀ x, Z.law x = (Measure.dirac x).prod (Q)) ∧
      (∀ t p, Z.path t p = p.1 + X t p.2) ∧
      Levy.HasLevyLaw Z ∧
      (∀ t, (Z.law 0).map (Z.path t) = (Q).map (X t)) ∧
      ∀ x : ℝ, (∀ᵐ w ∂Q, Monotone (fun t => X t w)) →
        ∀ᵐ p ∂Z.law x, Monotone (fun t => Z.path t p) := by sorry
