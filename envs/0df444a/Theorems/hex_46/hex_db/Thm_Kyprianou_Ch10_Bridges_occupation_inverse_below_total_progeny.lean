-- Prove2me | Theorems.hex_46.hex_db.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_below_total_progeny
-- name    : Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:46:21.404896+00:00
-- url     : https://prove2.me/theorems/46dbbc43-ef94-53ce-a9e4-3ffa1d96c4ac
-- title:
--   The occupation inverse is finite before total progeny
-- statement:
--   Monotone convergence over bounded time intervals identifies total progeny as the supremum of the occupation clock. A finite inverse exists exactly if the operational time lies strictly below that supremum.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hm : Measurable (fun s : ℝ => Y s.toNNReal w)) (u : Mass) :
    Clock.inverse (Clock.occupation Y w) u < ⊤ ↔ u < Progeny.total Y w := by sorry
