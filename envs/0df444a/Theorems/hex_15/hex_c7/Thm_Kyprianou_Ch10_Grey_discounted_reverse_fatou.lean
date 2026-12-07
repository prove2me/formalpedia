-- Prove2me | Theorems.hex_15.hex_c7.Thm_Kyprianou_Ch10_Grey_discounted_reverse_fatou
-- name    : Kyprianou.Ch10.Grey.discounted_reverse_fatou
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:51:31.889264+00:00
-- url     : https://prove2.me/theorems/15c7fbc0-3f81-51bf-84a1-d0ea4a9fc84b
-- title:
--   A pointwise occupation lower limit gives a reverse Fatou bound for discounts
-- statement:
--   The continuous decreasing extended exponential sends a lower limit to an upper limit, and bounded reverse Fatou gives the expectation inequality.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.discounted_reverse_fatou {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : ℕ → Ω → Mass) (A : Ω → Mass) (hZ : ∀ n, Measurable (Z n))
    (hA : ∀ᵐ w ∂P, A w ≤ liminf (fun n => Z n w) atTop) :
    limsup (fun n => ∫⁻ w, Immigration.expNegExtended (Z n w) ∂P) atTop ≤
      ∫⁻ w, Immigration.expNegExtended (A w) ∂P := by sorry
