-- Prove2me | Theorems.hex_07.hex_89.Thm_Kyprianou_Ch10_Grey_cumulant_cannot_cross_linear_root_barrier
-- name    : Kyprianou.Ch10.Grey.cumulant_cannot_cross_linear_root_barrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:00:02.460977+00:00
-- url     : https://prove2.me/theorems/078953ba-643e-5cbe-aa1c-a8dc7188fee6
-- title:
--   A local linear root barrier prevents downward cumulant contact
-- statement:
--   Extract a crossing interval confined to the barrier strip. Multiplying the distance to the lower edge by the integrating factor makes it nondecreasing, so it cannot reach zero there.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.cumulant_cannot_cross_linear_root_barrier (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {r b t C : ℝ}
    (ht : 0 ≤ t) (hrb : r < b) (hbθ : b ≤ (θ : ℝ))
    (hψ : ∀ v ∈ Icc r b, Mechanism.psi T (Real.toNNReal v) ≤ C * (v - r)) :
    r < u t θ := by sorry
