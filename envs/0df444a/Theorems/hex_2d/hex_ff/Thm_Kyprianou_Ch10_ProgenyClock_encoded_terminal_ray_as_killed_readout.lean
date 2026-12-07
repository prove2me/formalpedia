-- Prove2me | Theorems.hex_2d.hex_ff.Thm_Kyprianou_Ch10_ProgenyClock_encoded_terminal_ray_as_killed_readout
-- name    : Kyprianou.Ch10.ProgenyClock.encoded_terminal_ray_as_killed_readout
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:53:49.168051+00:00
-- url     : https://prove2.me/theorems/2dff3892-c497-5ff9-8d7e-b1d6e5fc1688
-- title:
--   An encoded terminal ray reconstructs the original stopped observations
-- statement:
--   The first coordinate is the live real position and the second coordinate records the absorbing cemetery.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.encoded_terminal_ray_as_killed_readout (V : Time → Option ℝ) (L : Mass)
    (hRay : ∀ t : Time, (encodeKilled (V t)).2 ≠ 0 ↔ L ≤ (t : Mass)) :
    V = fun t => Killing.atLifetime
      (fun s (_ : Unit) => (encodeKilled (V s)).1) (fun _ : Unit => L) t () := by sorry
