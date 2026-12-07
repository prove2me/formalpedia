-- Prove2me | Theorems.hex_1a.hex_cb.Thm_Kyprianou_Ch10_LampertiRepair_reverse_raw_forward_clock_recovers_original_path
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_raw_forward_clock_recovers_original_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:27:22.952091+00:00
-- url     : https://prove2.me/theorems/1acb7f96-2432-5793-bc72-dd618d04f466
-- title:
--   Reversing the finite reciprocal clock recovers each original driver coordinate
-- statement:
--   The double clock recovers physical time. Right continuity and positivity identify the two strict inverses.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_raw_forward_clock_recovers_original_path
    (X : Time → ℝ) (hX : Measurable X) (hNon : ∀ t, 0 ≤ X t)
    (hFin : ∀ t, Clock.reciprocal (fun s (_ : Unit) => X s) () t ≠ ⊤)
    (t : Time) :
    let A := Clock.reciprocal (fun s (_ : Unit) => X s) ()
    let Y (u : Time) (_ : Unit) := ENNReal.ofReal (X (Clock.inverse A (u : Mass)).toNNReal)
    let φ := Clock.inverse (Clock.occupation Y ()) (t : Mass)
    φ ≠ ⊤ ∧ Y φ.toNNReal () = ENNReal.ofReal (X t) := by sorry
