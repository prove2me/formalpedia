-- Prove2me | solution 1 for closure_mem_le_sSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:43.378386+00:00
-- url     : https://prove2.me/submissions/3692be81-769b-4c31-baa7-39a2fbcd2d2a

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup

set_option autoImplicit false
universe u v
open TopologicalSpace
theorem _root_.solution {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {s : Set E} (hs' : BddAbove s) {b : E} (hb : b ∈ closure s) :
  b ≤ sSup s := by
    have : s ⊆ Set.Iic (sSup s) := by
      intro x hx
      exact le_csSup hs' hx
    have : closure s ⊆ Set.Iic (sSup s) := by
      apply closure_minimal this isClosed_Iic
    exact this hb
