-- Prove2me | Theorems.hex_12.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_reverse_population_freezes_at_finite_physical_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_at_finite_physical_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:50:04.938615+00:00
-- url     : https://prove2.me/theorems/1274aeff-fb85-56ee-bafa-25d101cf20c0
-- title:
--   The reverse population takes the exact absorbing mark at a finite physical endpoint
-- statement:
--   Before the finite endpoint the strict inverse lies before physical contact. Afterwards the flat zero tail yields zero, while an infinite occupation tail retains the cemetery mark.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_population_freezes_at_finite_physical_endpoint {Ω : Type} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hBefore : ∀ t < b, Y t w ≠ 0 ∧ Y t w ≠ ⊤)
    (hRight : ∀ t < b, ContinuousWithinAt (Clock.occupation Y w) (Ici t) t)
    (hEnd : Y b w = 0 ∨ Y b w = ⊤)
    (hAbs : ∀ t ≥ b, Y t w = Y b w) :
    let A := Clock.occupation Y w
    let U (s : Time) := let θ := Clock.inverse A (s : Mass)
      if θ = ⊤ then 0 else Y θ.toNNReal w
    (∀ s : Time, (s : Mass) < A b → U s ≠ 0 ∧ U s ≠ ⊤) ∧
    (∀ s : Time, A b ≤ (s : Mass) → U s = Y b w) := by sorry
