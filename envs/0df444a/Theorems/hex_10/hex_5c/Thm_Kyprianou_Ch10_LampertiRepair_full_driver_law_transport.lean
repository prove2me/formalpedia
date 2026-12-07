-- Prove2me | Theorems.hex_10.hex_5c.Thm_Kyprianou_Ch10_LampertiRepair_full_driver_law_transport
-- name    : Kyprianou.Ch10.LampertiRepair.full_driver_law_transport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:22:34.492803+00:00
-- url     : https://prove2.me/theorems/105c6741-8b95-5013-9e3a-015161c6fd45
-- title:
--   The exact whole raw joint law transports all Lévy and independent-killing properties
-- statement:
--   Transfer initial laws, actual stationary independent increments and the exponential killing exponent through the common raw path and clock law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.full_driver_law_transport {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (R : Levy.PositiveJumpPaths D)
    (ζ : Ω → Mass) (κ : D → Mass) (T : Mechanism.Parameters)
    (hζ : Measurable ζ) (hκ : Measurable κ)
    (hLaw : Levy.HasLevyLaw R) (hInd : IndependentKilling R κ)
    (hLap : HasKilledLaplaceExponent R κ T)
    (hClock : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (R.law (x : ℝ)) κ T.killing)
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X.path s w) (Ici t) t)
    (hSame : ∀ x : ℝ, (X.law x).map (fun w => (ζ w,fun t => X.path t w)) =
      (R.law x).map (fun w => (κ w,fun t => R.path t w))) :
    Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧ HasKilledLaplaceExponent X ζ T ∧
    ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing := by sorry
