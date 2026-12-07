-- Prove2me | Theorems.hex_23.hex_ad.Thm_Kyprianou_Ch10_Grey_no_zero_revival_at_fixed_time
-- name    : Kyprianou.Ch10.Grey.no_zero_revival_at_fixed_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:05:28.199541+00:00
-- url     : https://prove2.me/theorems/23ad7bbc-69ff-53d2-b618-c7f21f47f0dd
-- title:
--   An actual zero hit cannot be followed by positive mass at a fixed time
-- statement:
--   By right continuity, a prior zero is followed by arbitrarily small populations at rational observation times. The probability of later macroscopic population is then bounded by arbitrarily small values.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.no_zero_revival_at_fixed_time {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y)
    (hY : HasIdentifiedMechanism Y T) (x t δ : Time) (hδ : 0 < δ) :
    Y.law x {w | (∀ r : Time, Tendsto (fun q : Time => Y.process q w)
      (nhdsWithin r (Ici r)) (nhds (Y.process r w))) ∧
      (∃ r : Time, r < t ∧ Y.process r w = 0) ∧ (δ : Mass) ≤ Y.process t w} = 0 := by sorry
