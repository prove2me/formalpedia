-- Prove2me | Theorems.hex_1f.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_volterra_equation_has_right_time_derivative
-- name    : Kyprianou.Ch10.LampertiRepair.volterra_equation_has_right_time_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:40:39.434472+00:00
-- url     : https://prove2.me/theorems/1f74677e-2cf0-5517-8708-e562fffd1550
-- title:
--   A forward Volterra equation yields its right time derivative
-- statement:
--   The bounded continuous generator kernel has right-continuous expectations by dominated convergence. The one-sided fundamental theorem gives the derivative.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.volterra_equation_has_right_time_derivative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (hRight : ∀ᵐ w ∂P, ∀ t : Time, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (H G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hBound : ∀ z, ‖G z‖ ≤ B)
    (c ψ : ℝ)
    (hVol : ∀ t : Time, (∫ w, H (Y t w) ∂P) = c + ψ *
      (∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ w, G (Y (Real.toNNReal s) w) ∂P))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun a : ℝ => ∫ w, H (Y (Real.toNNReal a) w) ∂P)
      (ψ * ∫ w, G (Y (Real.toNNReal t) w) ∂P) (Ici t) t := by sorry
