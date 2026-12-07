-- Prove2me | Theorems.hex_34.hex_fe.Thm_Kyprianou_Ch10_LampertiRepair_positive_finite_population_before_endpoints_has_compact_band
-- name    : Kyprianou.Ch10.LampertiRepair.positive_finite_population_before_endpoints_has_compact_band
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:27:05.353512+00:00
-- url     : https://prove2.me/theorems/34feb277-abfd-5a30-9719-849965f80cb7
-- title:
--   A compact physical interval before the endpoints has a strictly positive finite population band
-- statement:
--   Positive finite values and both one-sided limits provide local bounds; no downward jump excludes an infinite left limit, and no departure from a zero left limit excludes zero. A finite subcover gives uniform positive and finite bounds.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.Lattice.Fold

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.positive_finite_population_before_endpoints_has_compact_band (f : Time → Mass) (T : Time)
    (hVal : ∀ t ∈ Icc 0 T, 0 < f t ∧ f t < ⊤)
    (hR : ∀ t, Tendsto f (𝓝[≥] t) (𝓝 (f t)))
    (hL : ∀ t > 0, ∃ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l))
    (hNoDown : ∀ t > 0, ∀ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l) → l ≤ f t)
    (hNoZero : ∀ t > 0, Tendsto f (𝓝[<] t) (𝓝 (0 : Mass)) → f t = 0) :
    ∃ d D : Time, 0 < d ∧ ∀ t ∈ Icc 0 T, (d : Mass) < f t ∧ f t < (D : Mass) := by sorry
