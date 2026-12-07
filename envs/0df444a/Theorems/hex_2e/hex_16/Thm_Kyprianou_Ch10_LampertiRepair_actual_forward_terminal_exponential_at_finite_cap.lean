-- Prove2me | Theorems.hex_2e.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_terminal_exponential_at_finite_cap
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_terminal_exponential_at_finite_cap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:27:30.66413+00:00
-- url     : https://prove2.me/theorems/2e16f379-adfa-52b6-961b-90c1dd021b59
-- title:
--   The terminal exponential matches the actual finite-clock population
-- statement:
--   A genuine strict lower contact without negative jumps is zero; independent killing produces the correct zero test.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_terminal_exponential_at_finite_cap
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s : Time => X.path s w) (Ici t) t)
    (hx : 0 < X.path 0 w) (b u q : Time)
    (hCap : (b : Mass) = min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w))
    (hB : Clock.inverse (Clock.reciprocal X.path w) (u : Mass) ≤ Levy.firstStrictNegative X.path w) :
    (if (b : Mass) < kill w then Real.exp (-((q : ℝ)*X.path b w)) else 0) =
      (expNegMass q (lampertiForward X kill w u)).toReal := by sorry
