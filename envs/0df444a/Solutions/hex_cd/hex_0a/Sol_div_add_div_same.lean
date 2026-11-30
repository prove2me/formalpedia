-- Prove2me | solution 1 for div_add_div_same
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:31.007684+00:00
-- url     : https://prove2.me/submissions/2cf139b8-6d78-48bb-bfa9-e95f61cfbeaa

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction

set_option autoImplicit true
open scoped unitInterval
noncomputable section
theorem _root_.solution (a b c : ℝ) :
    a / c + b / c = (a + b) / c := by
  rw [add_div]
