-- Prove2me | solution 1 for FirstPassageLinearTransport.orbit_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:58:07.839838+00:00
-- url     : https://prove2.me/submissions/f182ef02-45d9-43c2-a611-d72006cdf3fb

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Nat
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_2b.hex_39.Thm_FirstPassageLinearTransport_shortcut_pos
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_3d.hex_c7.Thm_FirstPassageLinearTransport_orbit_succ
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero

set_option autoImplicit true
open FirstPassageLinearTransport
namespace FirstPassageLinearTransport
theorem _root_.solution {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit k n := by
  induction k with
  | zero => simpa
  | succ k ih =>
      rw [orbit_succ]
      exact shortcut_pos ih
end FirstPassageLinearTransport
