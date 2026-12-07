-- Prove2me | Theorems.hex_3f.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_encoded_stopped_path_lower_and_upper_observers
-- name    : Kyprianou.Ch10.LampertiRepair.encoded_stopped_path_lower_and_upper_observers
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:51:37.700075+00:00
-- url     : https://prove2.me/theorems/3f938f39-4d5f-5719-8654-e830e73bbb9e
-- title:
--   The stopped encoded path has measurable lower-lifetime and strict upper-exit observers
-- statement:
--   Countably many rational observations recover the lower terminal ray and every strict upper crossing visible immediately to its right.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.encoded_stopped_path_lower_and_upper_observers (z : ℝ) :
    let E := Time → ℝ × ℝ
    let r (q : ℚ) : Time := Real.toNNReal q
    let low (p : E) := ⨅ q : ℚ, if (p (r q)).2 ≠ 0 then (r q : Mass) else ⊤
    let up (p : E) := ⨅ q : ℚ, if (p (r q)).2 = 0 ∧ z < (p (r q)).1 then (r q : Mass) else ⊤
    Measurable low ∧ Measurable up ∧
    (∀ (p : E) (L : Mass), (∀ t : Time, (p t).2 ≠ 0 ↔ L ≤ (t : Mass)) → low p = L) ∧
    ∀ p : E,
      (∀ (t : Time) (a : Mass), (p t).2 = 0 → z < (p t).1 → (t : Mass) < a →
        ∃ q : ℚ, (r q : Mass) < a ∧ (p (r q)).2 = 0 ∧ z < (p (r q)).1) →
      up p = sInf {t : Mass | t ≠ ⊤ ∧ (p t.toNNReal).2 = 0 ∧ z < (p t.toNNReal).1} := by sorry
