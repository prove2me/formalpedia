-- Prove2me | Theorems.hex_37.hex_af.Thm_Kyprianou_Ch10_Grey_subcritical_flow_reciprocal_gap
-- name    : Kyprianou.Ch10.Grey.subcritical_flow_reciprocal_gap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:58:50.537407+00:00
-- url     : https://prove2.me/theorems/37af997b-1b1f-5569-bafd-084f121cd593
-- title:
--   The scaled subcritical cumulant is the exponential of the reciprocal gap
-- statement:
--   Separate the positive flow on its nonzero strip and integrate the reciprocal linearization exactly.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.subcritical_flow_reciprocal_gap (T : Mechanism.Parameters) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (ψc : Continuous (fun v : ℝ => Mechanism.psi T v.toNNReal))
    (ψp : ∀ v : ℝ, 0 < v → 0 < Mechanism.psi T v.toNNReal)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : 0 ≤ t) (θ : Time)
    (hv : 0 < u t θ) (hm : AntitoneOn (fun r => u r θ) (Ici 0)) :
    Real.exp (ρ*t) * u t θ =
      (θ : ℝ) * Real.exp (-ρ * (∫ s in u t θ..(θ : ℝ),
        (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal))) := by sorry
