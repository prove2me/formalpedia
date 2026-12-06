-- Prove2me | Theorems.hex_12.hex_94.Thm_Kyprianou_Ch09_B1_sourceStrictClockContactV1
-- name    : Kyprianou.Ch09.B1.sourceStrictClockContactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:42.117791+00:00
-- url     : https://prove2.me/theorems/12946181-b6a5-5757-a080-51cbd0cff613
-- title:
--   Boundary contact at a finite first strict crossing
-- statement:
--   Right continuity forces the path value at any finite strict upper entrance to be at least the entrance level.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.ConditionallyCompleteLattice.Basic
set_option autoImplicit false
open Filter Set Topology
open scoped NNReal Topology

/-- The finite first strict upcrossing of a right-continuous path attains
at least the boundary, even if the crossing itself is not strict at the
first time. The exclusion of time zero from the set does not matter. -/

theorem Kyprianou.Ch09.B1.sourceStrictClockContactV1 (Y : ℝ≥0 → ℝ) (z : ℝ) (T : ℝ≥0)
    (hY : ContinuousWithinAt Y (Ici T) T)
    (hT : sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ z < Y s ∧ t = ↑s}
      = (T : WithTop ℝ≥0)) :
    z ≤ Y T := by sorry
