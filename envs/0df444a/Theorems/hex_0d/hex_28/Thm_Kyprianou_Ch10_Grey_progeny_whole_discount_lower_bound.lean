-- Prove2me | Theorems.hex_0d.hex_28.Thm_Kyprianou_Ch10_Grey_progeny_whole_discount_lower_bound
-- name    : Kyprianou.Ch10.Grey.progeny_whole_discount_lower_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T19:27:17.373485+00:00
-- url     : https://prove2.me/theorems/0d28499c-a5da-536a-a623-8f53363f4089
-- title:
--   A uniform lower bound on right mesh discounts passes to whole progeny
-- statement:
--   Apply reverse Fatou at each integer horizon, then exhaust the entire time axis by those horizons.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.progeny_whole_discount_lower_bound {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q η : Time) (hη : 0 < η) (B : Mass)
    (hb : ∀ h : Time, 0 < h → h < η → ∀ n : ℕ,
      B ≤ ∫⁻ w, Immigration.expNegExtended ((↑(q*h) : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (h+(i : Time)*h) w) ∂Y.law x) :
    B ≤ ∫⁻ w, Immigration.expNegExtended ((q : Mass) * Progeny.total Y.process w) ∂Y.law x := by sorry
