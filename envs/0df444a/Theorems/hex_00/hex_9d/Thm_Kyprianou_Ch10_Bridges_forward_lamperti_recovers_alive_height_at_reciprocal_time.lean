-- Prove2me | Theorems.hex_00.hex_9d.Thm_Kyprianou_Ch10_Bridges_forward_lamperti_recovers_alive_height_at_reciprocal_time
-- name    : Kyprianou.Ch10.Bridges.forward_lamperti_recovers_alive_height_at_reciprocal_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:09:04.953903+00:00
-- url     : https://prove2.me/theorems/009d81bb-7138-56e1-a165-d584fc95bd67
-- title:
--   The forward Lamperti path recovers the living height at reciprocal occupation time
-- statement:
--   Apply finite integrated-clock inversion to the strictly positive reciprocal integrand. The observed physical time is earlier than strict negative passage and external killing.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.forward_lamperti_recovers_alive_height_at_reciprocal_time
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (ω : Ω)
    (r b : Time) (hr : r < b)
    (hPath : Measurable (fun s : ℝ => Clock.positiveReciprocal (X.path s.toNNReal ω)))
    (hFinite : Clock.reciprocal X.path ω b ≠ ⊤)
    (hk : (r : Mass) < kill ω) (ht : (r : Mass) < Levy.firstStrictNegative X.path ω) :
    lampertiForward X kill ω (Clock.reciprocal X.path ω r).toNNReal = ENNReal.ofReal (X.path r ω) := by sorry
