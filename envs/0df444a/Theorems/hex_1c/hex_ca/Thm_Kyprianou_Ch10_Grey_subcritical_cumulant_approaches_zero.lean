-- Prove2me | Theorems.hex_1c.hex_ca.Thm_Kyprianou_Ch10_Grey_subcritical_cumulant_approaches_zero
-- name    : Kyprianou.Ch10.Grey.subcritical_cumulant_approaches_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T16:11:54.048337+00:00
-- url     : https://prove2.me/theorems/1ccac98a-f119-5460-9d80-5900c1286989
-- title:
--   Positive subcritical cumulants decrease to zero with the finite origin slope
-- statement:
--   The compensated remainder gives the global lower linear bound, convexity gives a chord upper bound, and exponential comparison and the slope identify the two limits.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.subcritical_cumulant_approaches_zero (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hk : T.killing = 0) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ)
    (θ : Time) (hθ : 0 < θ) :
    let v := fun t : Time => u t θ
    (∀ s : ℝ, 0 ≤ s → ρ*s ≤ Mechanism.psi T s.toNNReal) ∧
    AntitoneOn (fun t : ℝ => u t θ) (Ici 0) ∧
    (∀ t : Time, 0 < v t ∧ v t ≤ (θ : ℝ)) ∧
    Tendsto v atTop (nhds 0) ∧
    Tendsto (fun t => Mechanism.psi T (v t).toNNReal / v t) atTop (nhds ρ) := by sorry
