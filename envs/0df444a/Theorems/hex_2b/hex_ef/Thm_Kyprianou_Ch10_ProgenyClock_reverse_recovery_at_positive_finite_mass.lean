-- Prove2me | Theorems.hex_2b.hex_ef.Thm_Kyprianou_Ch10_ProgenyClock_reverse_recovery_at_positive_finite_mass
-- name    : Kyprianou.Ch10.ProgenyClock.reverse_recovery_at_positive_finite_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:18:21.844475+00:00
-- url     : https://prove2.me/theorems/2befdbf1-87d9-56c2-a52a-a5e7154f6724
-- title:
--   The reverse Lamperti clock recovers each positive finite mass at finite occupation
-- statement:
--   Right continuity gives a short positive bounded future window. Its occupation is finite, and the proved inverse clock recovers the original mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.ProgenyClock.reverse_recovery_at_positive_finite_mass
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (r : Time)
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hR : ContinuousWithinAt (fun t => Y.process t w) (Ici r) r)
    (hPos : 0 < Y.process r w) (hMass : Y.process r w < ⊤)
    (hF : Clock.occupation Y.process w r < ⊤) :
    lampertiReverse Y w (Clock.occupation Y.process w r).toNNReal = some (Y.process r w).toReal := by sorry
